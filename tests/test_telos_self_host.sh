#!/usr/bin/env bash
set -euo pipefail

if [ "$#" -ne 3 ]; then
    echo "Usage: $0 <telos_stage0> <self_dir> <out_dir>" >&2
    exit 1
fi

TELOS_STAGE0="$1"
SELF_DIR="$2"
OUT_DIR="$3"

mkdir -p "$OUT_DIR"

echo "=== [1/6] Compiling C11 host shim ==="
cc -std=c11 -O2 -Wall -Wextra -Werror \
    -I/usr/lib/llvm-18/include \
    -c "$SELF_DIR/shim/telos_host_shim.c" \
    -o "$OUT_DIR/telos_host_shim.o"

echo "=== [2/6] Stage-0 (C++) -> Stage-1 (Telos) ==="
"$TELOS_STAGE0" ws build --dir "$SELF_DIR" -O2 \
    --emit-exe "$OUT_DIR/telos_stage1" \
    --link-obj "$OUT_DIR/telos_host_shim.o" \
    -L/usr/lib/llvm-18/lib -lLLVM-18 -lz3

echo "=== [3/6] Stage-1 (Telos) -> Stage-2 (Telos) [self-verifying all workspace modules + LLVM 18 emit] ==="
LD_LIBRARY_PATH="/usr/lib/llvm-18/lib:${LD_LIBRARY_PATH:-}" \
    "$OUT_DIR/telos_stage1" ws build --no-cache --dir "$SELF_DIR" -O2 \
    --emit-ir  "$OUT_DIR/stage2.ll" \
    --emit-obj "$OUT_DIR/stage2.o" \
    --emit-exe "$OUT_DIR/telos_stage2" \
    --link-obj "$OUT_DIR/telos_host_shim.o" \
    -L/usr/lib/llvm-18/lib -lLLVM-18 -lz3

echo "=== [4/6] Stage-2 (Telos) -> Stage-3 (Telos) [standalone, zero LD_LIBRARY_PATH] ==="
"$OUT_DIR/telos_stage2" ws build --no-cache --dir "$SELF_DIR" -O2 \
    --emit-ir  "$OUT_DIR/stage3.ll" \
    --emit-obj "$OUT_DIR/stage3.o" \
    --emit-exe "$OUT_DIR/telos_stage3" \
    --link-obj "$OUT_DIR/telos_host_shim.o" \
    -L/usr/lib/llvm-18/lib -lLLVM-18 -lz3

echo "=== [5/6] Hard Bit-for-Bit Fixed-Point Verification (Stage-2 == Stage-3) ==="
SHA_LL_2="$(sha256sum "$OUT_DIR/stage2.ll" | awk '{print $1}')"
SHA_LL_3="$(sha256sum "$OUT_DIR/stage3.ll" | awk '{print $1}')"
SHA_O_2="$(sha256sum "$OUT_DIR/stage2.o" | awk '{print $1}')"
SHA_O_3="$(sha256sum "$OUT_DIR/stage3.o" | awk '{print $1}')"

echo "stage2.ll sha256: $SHA_LL_2"
echo "stage3.ll sha256: $SHA_LL_3"
echo "stage2.o  sha256: $SHA_O_2"
echo "stage3.o  sha256: $SHA_O_3"

if [ "$SHA_LL_2" != "$SHA_LL_3" ] || ! cmp -s "$OUT_DIR/stage2.ll" "$OUT_DIR/stage3.ll"; then
    echo "FAIL: stage2.ll and stage3.ll differ!" >&2
    exit 1
fi

if [ "$SHA_O_2" != "$SHA_O_3" ] || ! cmp -s "$OUT_DIR/stage2.o" "$OUT_DIR/stage3.o"; then
    echo "FAIL: stage2.o and stage3.o differ!" >&2
    exit 1
fi

VER_OUT="$("$OUT_DIR/telos_stage3" --version)"
echo "telos_stage3 --version: $VER_OUT"
if [[ "$VER_OUT" != *"telos-self 1.0.0"* ]]; then
    echo "FAIL: unexpected --version output from telos_stage3: $VER_OUT" >&2
    exit 1
fi

echo "=== [6/6] Differential Correctness & Fail-Closed Rejection Suite ==="
DIFF_WS="$OUT_DIR/diff_ws"
rm -rf "$DIFF_WS"
mkdir -p "$DIFF_WS/modules"

cat > "$DIFF_WS/telos.workspace.json" <<'EOF'
{
  "schema_version": 1,
  "workspace_name": "diff_test",
  "default_format": "sexpr",
  "modules": [
    { "name": "diff_lib", "path": "modules/diff_lib.telos" },
    { "name": "diff_app", "path": "modules/diff_app.telos" }
  ]
}
EOF

cat > "$DIFF_WS/modules/diff_lib.telos" <<'EOF'
(module "diff_lib"
  (ir_version 10)

  (struct "Acc" (vis public)
    (field base i64)
    (field bonus i64))

  (fn "fn:make_acc" (name "make_acc") (export_c false) (vis public)
    (params (b i64) (x i64))
    (ret (struct "Acc"))
    (effects)
    (body
      (ret (struct_init "Acc" (var b) (var x)))))

  (fn "fn:sum_bytes" (name "sum_bytes") (export_c false) (vis public)
    (params (s (slice u8)))
    (ret i64)
    (effects read_mem)
    (requires (lte (slice_len (var s)) (i64 1000)))
    (ensures (gte (var result) (i64 0)))
    (body
      (let n i64 (slice_len (var s)))
      (let i i64 (i64 0))
      (let acc i64 (i64 0))
      (while (lt (var i) (var n))
        (invariant (gte (var i) (i64 0))
                   (lte (var i) (var n))
                   (gte (var acc) (i64 0))
                   (lte (var acc) (mul (var i) (i64 255))))
        (decreases (sub (var n) (var i)))
        (body
          (let b i64 (cast i64 (slice_index (var s) (var i))))
          (set acc (add (var acc) (var b)))
          (set i (add (var i) (i64 1)))))
      (ret (var acc))))
)
EOF

cat > "$DIFF_WS/modules/diff_app.telos" <<'EOF'
(module "diff_app"
  (ir_version 10)
  (import "diff_lib" (as "lib"))

  (fn "fn:main" (name "main") (export_c true) (vis public)
    (params)
    (ret i32)
    (effects read_mem write_mem alloc)
    (body
      (let v (vec u8) (vec_new u8))
      (expr (vec_push (var v) (cast u8 (i32 10))))
      (expr (vec_push (var v) (cast u8 (i32 15))))
      (expr (vec_push (var v) (cast u8 (i32 5))))
      (if (gt (vec_len (var v)) (i64 1000))
        (then (ret (i32 1))))
      (let total i64 (call "lib::fn:sum_bytes" (vec_as_slice (var v))))
      (let a (struct "lib::Acc") (call "lib::fn:make_acc" (var total) (i64 12)))
      (let res i64 (add (field (var a) base) (field (var a) bonus)))
      (ret (cast i32 (var res)))))
)
EOF

"$TELOS_STAGE0" ws build --dir "$DIFF_WS" -O2 --emit-exe "$OUT_DIR/diff_stage0"
"$OUT_DIR/telos_stage2" ws build --dir "$DIFF_WS" -O2 --emit-exe "$OUT_DIR/diff_stage2"
"$OUT_DIR/telos_stage2" verify --dir "$DIFF_WS"

set +e
"$OUT_DIR/diff_stage0"
RC_STAGE0=$?
"$OUT_DIR/diff_stage2"
RC_STAGE2=$?
set -e

echo "Differential exit codes: stage0=$RC_STAGE0 stage2=$RC_STAGE2 (expected 42)"
if [ "$RC_STAGE0" -ne 42 ] || [ "$RC_STAGE2" -ne 42 ]; then
    echo "FAIL: differential exit code mismatch (stage0=$RC_STAGE0, stage2=$RC_STAGE2, expected 42)" >&2
    exit 1
fi

# 15 Fail-Closed Negative Programs
NEG_DIR="$OUT_DIR/neg"
rm -rf "$NEG_DIR"
mkdir -p "$NEG_DIR"

# 1. Type mismatch (i32 returned from i64 fn)
cat > "$NEG_DIR/neg1_type.telos" <<'EOF'
(module "neg1_type"
  (ir_version 10)
  (fn "fn:bad" (name "bad") (vis public) (params) (ret i64) (effects)
    (body (ret (i32 7)))))
EOF

# 2. UseAfterMove (vec<u8> moved then read)
cat > "$NEG_DIR/neg2_uam.telos" <<'EOF'
(module "neg2_uam"
  (ir_version 10)
  (fn "fn:eat" (name "eat") (vis public) (params (v (vec u8))) (ret void) (effects) (body (ret)))
  (fn "fn:bad" (name "bad") (vis public) (params) (ret i64) (effects read_mem)
    (body
      (let v (vec u8) (vec_new u8))
      (expr (call "fn:eat" (var v)))
      (ret (vec_len (var v))))))
EOF

# 3. DivByZero (div a b with unbounded b)
cat > "$NEG_DIR/neg3_div0.telos" <<'EOF'
(module "neg3_div0"
  (ir_version 10)
  (fn "fn:bad" (name "bad") (vis public) (params (a i64) (b i64)) (ret i64) (effects)
    (body (ret (div (var a) (var b))))))
EOF

# 4. SliceOutOfBounds (slice_index s (slice_len s))
cat > "$NEG_DIR/neg4_oob.telos" <<'EOF'
(module "neg4_oob"
  (ir_version 10)
  (fn "fn:bad" (name "bad") (vis public) (params (s (slice u8))) (ret u8) (effects read_mem)
    (body (ret (slice_index (var s) (slice_len (var s)))))))
EOF

# 5. SignedOverflow (add a b with --strict-overflow)
cat > "$NEG_DIR/neg5_ovf.telos" <<'EOF'
(module "neg5_ovf"
  (ir_version 10)
  (fn "fn:bad" (name "bad") (vis public) (params (a i64) (b i64)) (ret i64) (effects)
    (body (ret (add (var a) (var b))))))
EOF

# 6. FieldAutoDerefPure (reading field through ref without read_mem effect)
cat > "$NEG_DIR/neg6_field_eff.telos" <<'EOF'
(module "neg6_field_eff"
  (ir_version 10)
  (struct "S" (vis public) (field x i64))
  (fn "fn:bad" (name "bad") (vis public) (params (r (ref (struct "S")))) (ret i64) (effects)
    (body (ret (field (var r) x)))))
EOF

# 7. MoveOwnedField (moving owned vec<u8> field out of a borrowed struct)
cat > "$NEG_DIR/neg7_move_field.telos" <<'EOF'
(module "neg7_move_field"
  (ir_version 10)
  (struct "S" (vis public) (field v (vec u8)))
  (fn "fn:eat" (name "eat") (vis public) (params (v (vec u8))) (ret void) (effects) (body (ret)))
  (fn "fn:bad" (name "bad") (vis public) (params (r (ref (struct "S")))) (ret void) (effects read_mem)
    (body (expr (call "fn:eat" (field (var r) v))) (ret))))
EOF

# 8. BadRecDecreases (recursive call with decreases measure that can go negative)
cat > "$NEG_DIR/neg8_rec_dec.telos" <<'EOF'
(module "neg8_rec_dec"
  (ir_version 10)
  (fn "fn:bad" (name "bad") (vis public) (params (n i64)) (ret i64) (effects)
    (decreases (var n))
    (body
      (if (lt (var n) (i64 0)) (then (ret (i64 0))))
      (ret (call "fn:bad" (sub (var n) (i64 1)))))))
EOF

# 9. ConstantTimeViolation (secret-dependent branch inside constant_time fn)
cat > "$NEG_DIR/neg9_ct.telos" <<'EOF'
(module "neg9_ct"
  (ir_version 10)
  (fn "fn:bad" (name "bad") (vis public) (constant_time true)
    (params (a u64) (b u64)) (ret i64) (effects)
    (body
      (if (eq (var a) (var b))
        (then (ret (i64 1)))
        (else (ret (i64 0)))))))
EOF

# 10. SliceLoadOutOfBounds (slice_load_u64_le on 7-byte slice rejected by Z3)
cat > "$NEG_DIR/neg10_sload_oob.telos" <<'EOF'
(module "neg10_sload_oob"
  (ir_version 10)
  (fn "fn:bad" (name "bad") (vis public) (params (s (slice u8))) (ret u64) (effects read_mem)
    (requires (gte (slice_len (var s)) (i64 7)))
    (body (ret (slice_load_u64_le (var s) (i64 0))))))
EOF

# 11. SliceCopyOutOfBounds (slice_copy exceeding dst len rejected by Z3)
cat > "$NEG_DIR/neg11_scopy_oob.telos" <<'EOF'
(module "neg11_scopy_oob"
  (ir_version 10)
  (fn "fn:bad" (name "bad") (vis public)
    (params (dst (mut_slice u8)) (src (slice u8))) (ret void) (effects read_mem write_mem)
    (requires (gte (slice_len (var dst)) (i64 4)) (gte (slice_len (var src)) (i64 8)))
    (body
      (slice_copy (var dst) (i64 0) (var src) (i64 0) (i64 5))
      (ret))))
EOF

# 12. SliceCopyRefWrapped ((ref (slice u8)) passed to slice_copy rejected by typecheck)
cat > "$NEG_DIR/neg12_scopy_ref.telos" <<'EOF'
(module "neg12_scopy_ref"
  (ir_version 10)
  (fn "fn:bad" (name "bad") (vis public)
    (params (dst (mut_slice u8)) (src (ref (slice u8)))) (ret void) (effects read_mem write_mem)
    (requires (gte (slice_len (var dst)) (i64 4)))
    (body
      (slice_copy (var dst) (i64 0) (var src) (i64 0) (i64 4))
      (ret))))
EOF

# 13. SliceCopyNeedsDrop ((mut_slice (vec u8)) passed to slice_copy rejected by borrowcheck)
cat > "$NEG_DIR/neg13_scopy_drop.telos" <<'EOF'
(module "neg13_scopy_drop"
  (ir_version 10)
  (fn "fn:bad" (name "bad") (vis public)
    (params (dst (mut_slice (vec u8))) (src (slice (vec u8)))) (ret void) (effects read_mem write_mem)
    (requires (gte (slice_len (var dst)) (i64 1)) (gte (slice_len (var src)) (i64 1)))
    (body
      (slice_copy (var dst) (i64 0) (var src) (i64 0) (i64 1))
      (ret))))
EOF

# 14. MatchNonResult ((match (i64 1) ...) rejected by typecheck)
cat > "$NEG_DIR/neg14_match_nonres.telos" <<'EOF'
(module "neg14_match_nonres"
  (ir_version 10)
  (fn "fn:bad" (name "bad") (vis public) (params) (ret i64) (effects)
    (body
      (match (i64 1)
        (arm "Ok" v (ret (var v)))
        (arm "Err" e (ret (i64 0)))))))
EOF

# 15. MatchMissingArm ((match ...) missing "Err" arm rejected by parser)
cat > "$NEG_DIR/neg15_match_missing.telos" <<'EOF'
(module "neg15_match_missing"
  (ir_version 10)
  (fn "fn:bad" (name "bad") (vis public) (params (r (result i64 i32))) (ret i64) (effects)
    (body
      (match (var r)
        (arm "Ok" v (ret (var v)))))))
EOF

expect_reject() {
    local label="$1"
    shift
    set +e
    "$@" >/dev/null 2>&1
    local rc=$?
    set -e
    if [ "$rc" -eq 0 ]; then
        echo "FAIL: negative test '$label' unexpectedly succeeded!" >&2
        exit 1
    fi
    echo "OK (rejected rc=$rc): $label"
}

expect_reject_diag() {
    local label="$1"
    local expect_pat="$2"
    shift 2
    set +e
    local out
    out="$("$@" 2>&1)"
    local rc=$?
    set -e
    if [ "$rc" -eq 0 ]; then
        echo "FAIL: negative test '$label' unexpectedly succeeded!" >&2
        exit 1
    fi
    if [[ "$out" != *"$expect_pat"* ]]; then
        echo "FAIL: negative test '$label' failed with unexpected diagnostic (expected '$expect_pat'):" >&2
        echo "$out" >&2
        exit 1
    fi
    echo "OK (rejected rc=$rc, matched '$expect_pat'): $label"
}

expect_reject "1. TypeMismatch"     "$OUT_DIR/telos_stage2" verify --input "$NEG_DIR/neg1_type.telos"
expect_reject "2. UseAfterMove"     "$OUT_DIR/telos_stage2" verify --input "$NEG_DIR/neg2_uam.telos"
expect_reject "3. DivByZero"        "$OUT_DIR/telos_stage2" verify --input "$NEG_DIR/neg3_div0.telos"
expect_reject "4. SliceOutOfBounds" "$OUT_DIR/telos_stage2" verify --input "$NEG_DIR/neg4_oob.telos"
expect_reject "5. SignedOverflow"     "$OUT_DIR/telos_stage2" verify --input "$NEG_DIR/neg5_ovf.telos" --strict-overflow
expect_reject "6. FieldAutoDerefPure" "$OUT_DIR/telos_stage2" verify --input "$NEG_DIR/neg6_field_eff.telos"
expect_reject "7. MoveOwnedField"     "$OUT_DIR/telos_stage2" verify --input "$NEG_DIR/neg7_move_field.telos"
expect_reject "8. BadRecDecreases"    "$OUT_DIR/telos_stage2" verify --input "$NEG_DIR/neg8_rec_dec.telos"

expect_reject_diag "9. ConstantTimeViolation" "[ct=ct_violation]"       "$OUT_DIR/telos_stage2" verify --input "$NEG_DIR/neg9_ct.telos"
expect_reject_diag "10. SliceLoadOutOfBounds" "[vc=slice_oob]"          "$OUT_DIR/telos_stage2" verify --input "$NEG_DIR/neg10_sload_oob.telos"
expect_reject_diag "11. SliceCopyOutOfBounds" "[vc=slice_oob]"          "$OUT_DIR/telos_stage2" verify --input "$NEG_DIR/neg11_scopy_oob.telos"
expect_reject_diag "12. SliceCopyRefWrapped"  "[type=type_mismatch]"    "$OUT_DIR/telos_stage2" verify --input "$NEG_DIR/neg12_scopy_ref.telos"
expect_reject_diag "13. SliceCopyNeedsDrop"   "slice_copy requires copyable"   "$OUT_DIR/telos_stage2" verify --input "$NEG_DIR/neg13_scopy_drop.telos"
expect_reject_diag "14. MatchNonResult"       "[type=type_mismatch]"           "$OUT_DIR/telos_stage2" verify --input "$NEG_DIR/neg14_match_nonres.telos"
expect_reject_diag "15. MatchMissingArm"      "match requires Ok and Err arms" "$OUT_DIR/telos_stage2" verify --input "$NEG_DIR/neg15_match_missing.telos"

# Fail-closed build gate: rejected program must NOT emit IR artifact
rm -f "$NEG_DIR/should_not_exist.ll"
expect_reject "Fail-closed build (DivByZero)" "$OUT_DIR/telos_stage2" build --input "$NEG_DIR/neg3_div0.telos" --emit-ir "$NEG_DIR/should_not_exist.ll"
if [ -e "$NEG_DIR/should_not_exist.ll" ]; then
    echo "FAIL: fail-closed build emitted artifact on rejected program!" >&2
    exit 1
fi

echo "=== [C1-1/3] Native ws test & C1 Feature Suite (telos_stage2) ==="
C1_WS="$OUT_DIR/c1_ws"
rm -rf "$C1_WS"
mkdir -p "$C1_WS/modules"

cat > "$C1_WS/telos.workspace.json" <<'EOF'
{
  "schema_version": 1,
  "workspace_name": "c1_suite",
  "default_format": "sexpr",
  "modules": [
    { "name": "c1_suite", "path": "modules/c1_suite.telos" }
  ]
}
EOF

cat > "$C1_WS/modules/c1_suite.telos" <<'EOF'
(module "c1_suite"
  (ir_version 10)

  (fn "fn:noop" (name "noop") (export_c false) (vis private)
    (params) (ret void) (effects) (body (ret)))

  (fn "fn:consume_vec" (name "consume_vec") (export_c false) (vis private)
    (params (v (vec u8))) (ret i64) (effects read_mem)
    (body (ret (vec_len (var v)))))

  (fn "fn:test_rem_u16" (name "test_rem_u16") (export_c false) (vis public)
    (params (a i64) (b i64)) (ret i64) (effects)
    (requires (gt (var b) (i64 0)) (gte (var a) (i64 0)) (lte (var a) (i64 1000)))
    (body
      (let r i64 (rem (var a) (var b)))
      (let x u16 (add (u16 1000) (u16 234)))
      (ret (add (var r) (cast i64 (var x))))))

  (fn "fn:test_float_bitcast" (name "test_float_bitcast") (export_c false) (vis public)
    (params) (ret u64) (effects)
    (body
      (let f f32 (add (f32 1.5) (f32 2.5)))
      (let fb u32 (bitcast u32 (var f)))
      (let d f64 (mul (f64 3.0) (f64 2.5)))
      (let db u64 (bitcast u64 (var d)))
      (let d2 f64 (bitcast f64 (var db)))
      (let i i64 (cast i64 (var d2)))
      (ret (add (add (cast u64 (var fb)) (var db)) (cast u64 (var i))))))

  (fn "fn:test_endian_copy" (name "test_endian_copy") (export_c false) (vis public)
    (params (v u64)) (ret u64) (effects read_mem write_mem)
    (body
      (let src (stack_buf u8 16) (stack_buf_zero u8 16))
      (let dst (stack_buf u8 16) (stack_buf_zero u8 16))
      (slice_store_u64_le src (i64 0) (var v))
      (slice_copy (buf_as_mut_slice dst) (i64 8) (buf_as_slice src) (i64 0) (i64 8))
      (ret (slice_load_u64_le (buf_as_slice dst) (i64 8)))))

  (fn "fn:test_match_rev" (name "test_match_rev") (export_c false) (vis public)
    (params (is_err bool)) (ret i64) (effects)
    (body
      (let r (result i64 i32) (ok i64 i32 (i64 99)))
      (if (var is_err) (then (set r (err i64 i32 (i32 7)))))
      (match (var r)
        (arm "Err" e (ret (cast i64 (var e))))
        (arm "Ok" v (ret (var v))))))

  (fn "fn:test_match_wildcard" (name "test_match_wildcard") (export_c false) (vis public)
    (params (is_err bool)) (ret i64) (effects read_mem write_mem alloc)
    (body
      (let v (vec u8) (vec_new u8))
      (expr (vec_push (var v) (cast u8 (i32 1))))
      (let r (result (vec u8) i32) (ok (vec u8) i32 (var v)))
      (if (var is_err) (then (set r (err (vec u8) i32 (i32 11)))))
      (match (var r)
        (arm "Ok" _ (ret (i64 55)))
        (arm "Err" e (ret (cast i64 (var e)))))))

  (fn "fn:test_match_empty_unmoved" (name "test_match_empty_unmoved") (export_c false) (vis public)
    (params (take_ok bool)) (ret i64) (effects read_mem write_mem alloc)
    (body
      (let x (vec u8) (vec_new u8))
      (expr (vec_push (var x) (cast u8 (i32 10))))
      (expr (vec_push (var x) (cast u8 (i32 20))))
      (let y (vec u8) (vec_new u8))
      (expr (vec_push (var y) (cast u8 (i32 30))))
      (let r (result (vec u8) i32) (err (vec u8) i32 (i32 5)))
      (if (var take_ok) (then (set r (ok (vec u8) i32 (var y)))))
      (match (var r)
        (arm "Ok" x)
        (arm "Err" _))
      (ret (vec_len (var x)))))

  (fn "fn:test_match_empty_moved" (name "test_match_empty_moved") (export_c false) (vis public)
    (params (take_ok bool)) (ret i64) (effects read_mem write_mem alloc)
    (body
      (let x (vec u8) (vec_new u8))
      (expr (vec_push (var x) (cast u8 (i32 1))))
      (let n i64 (call "fn:consume_vec" (var x)))
      (let y (vec u8) (vec_new u8))
      (expr (vec_push (var y) (cast u8 (i32 2))))
      (let r (result (vec u8) i32) (err (vec u8) i32 (i32 3)))
      (if (var take_ok) (then (set r (ok (vec u8) i32 (var y)))))
      (match (var r)
        (arm "Ok" x)
        (arm "Err" _))
      (ret (var n))))

  (fn "fn:test_match_void_shadow" (name "test_match_void_shadow") (export_c false) (vis public)
    (params (is_err bool)) (ret i64) (effects)
    (body
      (let x i64 (i64 77))
      (let r (result void i32) (ok void i32 (call "fn:noop")))
      (if (var is_err) (then (set r (err void i32 (i32 9)))))
      (let out i64 (i64 0))
      (match (var r)
        (arm "Ok" x (set out (i64 100)))
        (arm "Err" e (set out (cast i64 (var e)))))
      (ret (add (var x) (var out)))))

  (test "c1_rem_u16" (target "fn:test_rem_u16") (args (i64 29) (i64 6)) (expect (i64 1239)))
  (test "c1_float_bitcast" (target "fn:test_float_bitcast") (args) (expect (u64 4620130268810838023)))
  (test "c1_endian_copy" (target "fn:test_endian_copy") (args (u64 72623859790382856)) (expect (u64 72623859790382856)))
  (test "c1_match_rev_ok" (target "fn:test_match_rev") (args (bool false)) (expect (i64 99)))
  (test "c1_match_rev_err" (target "fn:test_match_rev") (args (bool true)) (expect (i64 7)))
  (test "c1_match_wild_ok" (target "fn:test_match_wildcard") (args (bool false)) (expect (i64 55)))
  (test "c1_match_wild_err" (target "fn:test_match_wildcard") (args (bool true)) (expect (i64 11)))
  (test "c1_match_empty_unmoved_ok" (target "fn:test_match_empty_unmoved") (args (bool true)) (expect (i64 2)))
  (test "c1_match_empty_unmoved_err" (target "fn:test_match_empty_unmoved") (args (bool false)) (expect (i64 2)))
  (test "c1_match_empty_moved_ok" (target "fn:test_match_empty_moved") (args (bool true)) (expect (i64 1)))
  (test "c1_match_empty_moved_err" (target "fn:test_match_empty_moved") (args (bool false)) (expect (i64 1)))
  (test "c1_match_void_shadow_ok" (target "fn:test_match_void_shadow") (args (bool false)) (expect (i64 177)))
  (test "c1_match_void_shadow_err" (target "fn:test_match_void_shadow") (args (bool true)) (expect (i64 86)))
)
EOF

"$OUT_DIR/telos_stage2" verify --dir "$C1_WS"
WS_TEST_OUT="$("$OUT_DIR/telos_stage2" ws test --dir "$C1_WS")"
printf '%s\n' "$WS_TEST_OUT"
if [[ "$WS_TEST_OUT" != *"ws test: 13/13 passed"* ]]; then
    echo "FAIL: expected 'ws test: 13/13 passed' in ws test output" >&2
    exit 1
fi

echo "=== [C1-2/3] LLVM IR memory(none) Soundness Check ==="
cat > "$OUT_DIR/c1_soundness.telos" <<'EOF'
(module "c1_soundness"
  (ir_version 10)
  (fn "fn:pure_wildcard_drop" (name "pure_wildcard_drop") (export_c false) (vis public)
    (params (r (result (vec u8) i32)))
    (ret i64)
    (effects)
    (body
      (match (var r)
        (arm "Ok" _ (ret (i64 1)))
        (arm "Err" e (ret (cast i64 (var e)))))))
  (fn "fn:pure_no_drop" (name "pure_no_drop") (export_c false) (vis public)
    (params (x i64))
    (ret i64)
    (effects)
    (body (ret (add (var x) (i64 1))))))
EOF

rm -f "$OUT_DIR/c1_soundness.ll"
"$OUT_DIR/telos_stage2" build --input "$OUT_DIR/c1_soundness.telos" --emit-ir "$OUT_DIR/c1_soundness.ll"

PURE_DROP_LINE="$(grep -E '^define .*@__telos_m[0-9]+_pure_wildcard_drop\(' "$OUT_DIR/c1_soundness.ll" || true)"
PURE_NODROP_LINE="$(grep -E '^define .*@__telos_m[0-9]+_pure_no_drop\(' "$OUT_DIR/c1_soundness.ll" || true)"
if [ -z "$PURE_DROP_LINE" ] || [ -z "$PURE_NODROP_LINE" ] || [[ "$PURE_DROP_LINE" == *$'\n'* ]] || [[ "$PURE_NODROP_LINE" == *$'\n'* ]]; then
    echo "FAIL: could not uniquely locate soundness test functions in $OUT_DIR/c1_soundness.ll" >&2
    exit 1
fi
if [[ "$PURE_DROP_LINE" == *"memory(none)"* ]]; then
    echo "FAIL: pure_wildcard_drop erroneously emitted memory(none): $PURE_DROP_LINE" >&2
    exit 1
fi
if [[ "$PURE_NODROP_LINE" != *"memory(none)"* ]]; then
    echo "FAIL: pure_no_drop missing expected memory(none) sanity attribute: $PURE_NODROP_LINE" >&2
    exit 1
fi
echo "OK: pure_wildcard_drop omits memory(none); pure_no_drop retains memory(none)"

echo "=== [C1-3/3] Stage-0 vs Stage-2 C1 Feature Differential Test ==="
C1_DIFF_WS="$OUT_DIR/c1_diff_ws"
rm -rf "$C1_DIFF_WS"
mkdir -p "$C1_DIFF_WS/modules"

cat > "$C1_DIFF_WS/telos.workspace.json" <<'EOF'
{
  "schema_version": 1,
  "workspace_name": "c1_diff_test",
  "default_format": "sexpr",
  "modules": [
    { "name": "c1_diff_app", "path": "modules/c1_diff_app.telos" }
  ]
}
EOF

cat > "$C1_DIFF_WS/modules/c1_diff_app.telos" <<'EOF'
(module "c1_diff_app"
  (ir_version 10)

  (fn "fn:check_tag" (name "check_tag") (export_c false) (vis private)
    (params (x u64)) (ret (result i64 i32)) (effects)
    (body
      (if (eq (var x) (u64 4620130267728707584))
        (then (ret (ok i64 i32 (i64 73))))
        (else (ret (err i64 i32 (i32 9)))))))

  (fn "fn:main" (name "main") (export_c true) (vis public)
    (params) (ret i32) (effects read_mem write_mem)
    (body
      (let d f64 (mul (f64 3.0) (f64 2.5)))
      (let bits u64 (bitcast u64 (var d)))
      (let src (stack_buf u8 16) (stack_buf_zero u8 16))
      (let dst (stack_buf u8 16) (stack_buf_zero u8 16))
      (slice_store_u64_le src (i64 0) (var bits))
      (slice_copy (buf_as_mut_slice dst) (i64 8) (buf_as_slice src) (i64 0) (i64 8))
      (let loaded u64 (slice_load_u64_le (buf_as_slice dst) (i64 8)))
      (let r (result i64 i32) (call "fn:check_tag" (var loaded)))
      (match (var r)
        (arm "Err" e (ret (var e)))
        (arm "Ok" v (ret (cast i32 (var v)))))))
)
EOF

"$OUT_DIR/telos_stage2" verify --dir "$C1_DIFF_WS"
for OPT_FLAG in -O0 -O2; do
    "$TELOS_STAGE0" ws build --dir "$C1_DIFF_WS" "$OPT_FLAG" --emit-exe "$OUT_DIR/c1_diff_stage0_${OPT_FLAG#-}"
    "$OUT_DIR/telos_stage2" ws build --dir "$C1_DIFF_WS" "$OPT_FLAG" --emit-exe "$OUT_DIR/c1_diff_stage2_${OPT_FLAG#-}"
    set +e
    "$OUT_DIR/c1_diff_stage0_${OPT_FLAG#-}"
    RC_C1_STAGE0=$?
    "$OUT_DIR/c1_diff_stage2_${OPT_FLAG#-}"
    RC_C1_STAGE2=$?
    set -e
    echo "C1 differential ($OPT_FLAG) exit codes: stage0=$RC_C1_STAGE0 stage2=$RC_C1_STAGE2 (expected 73)"
    if [ "$RC_C1_STAGE0" -ne 73 ] || [ "$RC_C1_STAGE2" -ne 73 ]; then
        echo "FAIL: C1 differential ($OPT_FLAG) exit code mismatch (stage0=$RC_C1_STAGE0, stage2=$RC_C1_STAGE2, expected 73)" >&2
        exit 1
    fi
done

echo "=== [C2-1/4] C2 Fail-Closed Negative Suite (telos_stage2) ==="
C2_NEG_DIR="$OUT_DIR/c2_neg"
rm -rf "$C2_NEG_DIR"
mkdir -p "$C2_NEG_DIR"

# 1. Unconsumed linear_handle ([borrow=linear_leak])
cat > "$C2_NEG_DIR/c2_neg1_lin_leak.telos" <<'EOF'
(module "c2_neg1_lin_leak"
  (ir_version 10)
  (fn "fn:bad" (name "bad") (vis public) (params (h (linear_handle "Tok"))) (ret void) (effects)
    (body (ret))))
EOF

# 2. extern call without ffi effect ([type=effect])
cat > "$C2_NEG_DIR/c2_neg2_ext_ffi.telos" <<'EOF'
(module "c2_neg2_ext_ffi"
  (ir_version 10)
  (extern "ext:abs" (c_name "abs") (params (x i32)) (ret i32) (effects ffi))
  (fn "fn:bad" (name "bad") (vis public) (params (x i32)) (ret i32) (effects)
    (body (ret (call "ext:abs" (var x))))))
EOF

# 3. call_indirect argument type mismatch ([type=type_mismatch])
cat > "$C2_NEG_DIR/c2_neg3_ci_tm.telos" <<'EOF'
(module "c2_neg3_ci_tm"
  (ir_version 10)
  (fn "fn:bad" (name "bad") (vis public)
    (params (fp (fn_ptr (params i64) (ret i64) (effects)))) (ret i64) (effects)
    (body (ret (call_indirect (var fp) (i32 7))))))
EOF

# 4. Same-call vec_borrow_mut + vec_reserve aliasing ([borrow=borrow_conflict])
cat > "$C2_NEG_DIR/c2_neg4_vec_alias.telos" <<'EOF'
(module "c2_neg4_vec_alias"
  (ir_version 10)
  (fn "fn:take" (name "take") (vis private)
    (params (r (mut_ref i64)) (res (result i64 i32))) (ret void) (effects)
    (body (ret)))
  (fn "fn:bad" (name "bad") (vis public) (params) (ret void) (effects read_mem write_mem alloc)
    (body
      (let v (vec i64) (vec_new i64))
      (expr (vec_push (var v) (i64 1)))
      (if (gt (vec_len (var v)) (i64 0))
        (then (expr (call "fn:take" (vec_borrow_mut (var v) (i64 0)) (vec_reserve (var v) (i64 16))))))
      (ret))))
EOF

# 5. with_lock without lock effect ([type=effect])
cat > "$C2_NEG_DIR/c2_neg5_lock_eff.telos" <<'EOF'
(module "c2_neg5_lock_eff"
  (ir_version 10)
  (fn "fn:bad" (name "bad") (vis public) (params (m (ref (mutex i64)))) (ret i64) (effects read_mem write_mem)
    (body
      (let out i64 (i64 0))
      (with_lock (var m) g
        (set out (deref (var g))))
      (ret (var out)))))
EOF

# 6. Re-entrant with_lock on same mutex ([borrow=borrow_conflict])
cat > "$C2_NEG_DIR/c2_neg6_reent_lock.telos" <<'EOF'
(module "c2_neg6_reent_lock"
  (ir_version 10)
  (fn "fn:bad" (name "bad") (vis public) (params (m (ref (mutex i64)))) (ret i64) (effects read_mem write_mem lock)
    (body
      (let out i64 (i64 0))
      (with_lock (var m) g1
        (with_lock (var m) g2
          (set out (add (deref (var g1)) (deref (var g2))))))
      (ret (var out)))))
EOF

# 7. atomic_load with release ordering ([type=type_mismatch])
cat > "$C2_NEG_DIR/c2_neg7_at_ord.telos" <<'EOF'
(module "c2_neg7_at_ord"
  (ir_version 10)
  (fn "fn:bad" (name "bad") (vis public) (params (a (ref (atomic i64)))) (ret i64) (effects read_mem lock)
    (body (ret (atomic_load release (var a))))))
EOF

# 8. spawn without thread effect ([type=effect])
cat > "$C2_NEG_DIR/c2_neg8_spawn_eff.telos" <<'EOF'
(module "c2_neg8_spawn_eff"
  (ir_version 10)
  (fn "fn:w" (name "w") (vis private) (params (x i64)) (ret i64) (effects) (body (ret (var x))))
  (fn "fn:bad" (name "bad") (vis public) (params) (ret i64) (effects alloc)
    (body
      (let th (thread_handle i64) (spawn "fn:w" (i64 1)))
      (ret (join th)))))
EOF

# 9. Double join on same thread_handle ([borrow=use_after_move])
cat > "$C2_NEG_DIR/c2_neg9_dbl_join.telos" <<'EOF'
(module "c2_neg9_dbl_join"
  (ir_version 10)
  (fn "fn:w" (name "w") (vis private) (params (x i64)) (ret i64) (effects) (body (ret (var x))))
  (fn "fn:bad" (name "bad") (vis public) (params) (ret i64) (effects alloc thread)
    (body
      (let th (thread_handle i64) (spawn "fn:w" (i64 1)))
      (let a i64 (join th))
      (let b i64 (join th))
      (ret (add (var a) (var b))))))
EOF

# 10. Unjoined thread_handle ([borrow=linear_leak])
cat > "$C2_NEG_DIR/c2_neg10_unjoined.telos" <<'EOF'
(module "c2_neg10_unjoined"
  (ir_version 10)
  (fn "fn:w" (name "w") (vis private) (params (x i64)) (ret i64) (effects) (body (ret (var x))))
  (fn "fn:bad" (name "bad") (vis public) (params) (ret void) (effects alloc thread)
    (body
      (let th (thread_handle i64) (spawn "fn:w" (i64 1)))
      (ret))))
EOF

# 11. Mutating a spawn-pinned local before join ([borrow=borrow_conflict])
cat > "$C2_NEG_DIR/c2_neg11_spawn_pin.telos" <<'EOF'
(module "c2_neg11_spawn_pin"
  (ir_version 10)
  (fn "fn:w" (name "w") (vis private) (params (p (ref i64))) (ret i64) (effects read_mem)
    (body (ret (deref (var p)))))
  (fn "fn:bad" (name "bad") (vis public) (params) (ret i64) (effects read_mem write_mem alloc thread)
    (body
      (let x i64 (i64 10))
      (let th (thread_handle i64) (spawn "fn:w" (borrow x)))
      (set x (i64 20))
      (ret (join th)))))
EOF

# 12. Returning (spawn ...) from a function ([type=type_mismatch])
cat > "$C2_NEG_DIR/c2_neg12_ret_spawn.telos" <<'EOF'
(module "c2_neg12_ret_spawn"
  (ir_version 10)
  (fn "fn:w" (name "w") (vis private) (params (x i64)) (ret i64) (effects) (body (ret (var x))))
  (fn "fn:bad" (name "bad") (vis public) (params) (ret (thread_handle i64)) (effects alloc thread)
    (body (ret (spawn "fn:w" (i64 1))))))
EOF

# 13. Constant-time secret laundering through spawn+join ([ct=ct_violation])
cat > "$C2_NEG_DIR/c2_neg13_ct_spawn.telos" <<'EOF'
(module "c2_neg13_ct_spawn"
  (ir_version 10)
  (fn "fn:id" (name "id") (vis private) (params (x u64)) (ret u64) (effects) (body (ret (var x))))
  (fn "fn:bad" (name "bad") (vis public) (constant_time true)
    (params (sec u64)) (ret i64) (effects alloc thread)
    (body
      (let th (thread_handle u64) (spawn "fn:id" (var sec)))
      (let v u64 (join th))
      (if (eq (var v) (u64 0))
        (then (ret (i64 1)))
        (else (ret (i64 0)))))))
EOF

# 14. VC guard havoc across condvar_wait ([vc=slice_oob])
cat > "$C2_NEG_DIR/c2_neg14_cv_havoc.telos" <<'EOF'
(module "c2_neg14_cv_havoc"
  (ir_version 10)
  (fn "fn:bad" (name "bad") (vis public)
    (params (m (ref (mutex i64))) (cv (ref condvar)) (s (slice u8)))
    (ret u8) (effects read_mem write_mem lock)
    (body
      (let out u8 (cast u8 (i32 0)))
      (with_lock (var m) g
        (if (and (gte (deref (var g)) (i64 0)) (lt (deref (var g)) (slice_len (var s))))
          (then
            (condvar_wait (var cv) (var m))
            (set out (slice_index (var s) (deref (var g)))))))
      (ret (var out)))))
EOF

# 15. (ref (struct WithMutex)) on export_c true C boundary (fail-closed build)
cat > "$C2_NEG_DIR/c2_neg15_abi_mtx.telos" <<'EOF'
(module "c2_neg15_abi_mtx"
  (ir_version 10)
  (struct "WithMutex" (vis public) (field m (mutex i64)))
  (fn "fn:bad" (name "bad") (export_c true) (vis public)
    (params (p (ref (struct "WithMutex")))) (ret i64) (effects)
    (body (ret (i64 0)))))
EOF

# 16. Double aligned_free_bytes on linear_handle ([borrow=use_after_move])
cat > "$C2_NEG_DIR/c2_neg16_dbl_free.telos" <<'EOF'
(module "c2_neg16_dbl_free"
  (ir_version 10)
  (fn "fn:bad" (name "bad") (vis public)
    (params (h (linear_handle "RawBuf"))) (ret void) (effects alloc ffi)
    (body
      (aligned_free_bytes (var h))
      (aligned_free_bytes (var h))
      (ret))))
EOF

expect_reject_diag "C2-1. UnconsumedLinearHandle"  "[borrow=linear_leak]"     "$OUT_DIR/telos_stage2" verify --input "$C2_NEG_DIR/c2_neg1_lin_leak.telos"
expect_reject_diag "C2-2. ExternWithoutFFI"        "[type=effect]"            "$OUT_DIR/telos_stage2" verify --input "$C2_NEG_DIR/c2_neg2_ext_ffi.telos"
expect_reject_diag "C2-3. CallIndirectMismatch"    "[type=type_mismatch]"     "$OUT_DIR/telos_stage2" verify --input "$C2_NEG_DIR/c2_neg3_ci_tm.telos"
expect_reject_diag "C2-4. VecBorrowMutReserveAlias" "[borrow=borrow_conflict]" "$OUT_DIR/telos_stage2" verify --input "$C2_NEG_DIR/c2_neg4_vec_alias.telos"
expect_reject_diag "C2-5. WithLockWithoutLock"     "[type=effect]"            "$OUT_DIR/telos_stage2" verify --input "$C2_NEG_DIR/c2_neg5_lock_eff.telos"
expect_reject_diag "C2-6. ReentrantWithLock"       "[borrow=borrow_conflict]" "$OUT_DIR/telos_stage2" verify --input "$C2_NEG_DIR/c2_neg6_reent_lock.telos"
expect_reject_diag "C2-7. AtomicLoadRelease"       "[type=type_mismatch]"     "$OUT_DIR/telos_stage2" verify --input "$C2_NEG_DIR/c2_neg7_at_ord.telos"
expect_reject_diag "C2-8. SpawnWithoutThread"      "[type=effect]"            "$OUT_DIR/telos_stage2" verify --input "$C2_NEG_DIR/c2_neg8_spawn_eff.telos"
expect_reject_diag "C2-9. DoubleJoin"              "[borrow=use_after_move]"  "$OUT_DIR/telos_stage2" verify --input "$C2_NEG_DIR/c2_neg9_dbl_join.telos"
expect_reject_diag "C2-10. UnjoinedThreadHandle"   "[borrow=linear_leak]"     "$OUT_DIR/telos_stage2" verify --input "$C2_NEG_DIR/c2_neg10_unjoined.telos"
expect_reject_diag "C2-11. MutateSpawnPinnedLocal" "[borrow=borrow_conflict]" "$OUT_DIR/telos_stage2" verify --input "$C2_NEG_DIR/c2_neg11_spawn_pin.telos"
expect_reject_diag "C2-12. ReturnSpawnExpr"        "[type=type_mismatch]"     "$OUT_DIR/telos_stage2" verify --input "$C2_NEG_DIR/c2_neg12_ret_spawn.telos"
expect_reject_diag "C2-13. CTSecretViaSpawnJoin"   "[ct=ct_violation]"        "$OUT_DIR/telos_stage2" verify --input "$C2_NEG_DIR/c2_neg13_ct_spawn.telos"
expect_reject_diag "C2-14. VCHavocAcrossCondvar"   "[vc=slice_oob]"           "$OUT_DIR/telos_stage2" verify --input "$C2_NEG_DIR/c2_neg14_cv_havoc.telos"

rm -f "$C2_NEG_DIR/c2_neg15_abi_mtx.ll"
expect_reject_diag "C2-15. RefWithMutexExportC" "LLVM IR emission failed" "$OUT_DIR/telos_stage2" build --input "$C2_NEG_DIR/c2_neg15_abi_mtx.telos" --emit-ir "$C2_NEG_DIR/c2_neg15_abi_mtx.ll"
if [ -e "$C2_NEG_DIR/c2_neg15_abi_mtx.ll" ]; then
    echo "FAIL: C2-15 fail-closed build emitted .ll artifact on export_c (ref (struct WithMutex))!" >&2
    exit 1
fi

expect_reject_diag "C2-16. DoubleAlignedFreeLinear" "[borrow=use_after_move]" "$OUT_DIR/telos_stage2" verify --input "$C2_NEG_DIR/c2_neg16_dbl_free.telos"

echo "=== [C2-2/4] C2 Positive ws test & Concurrency Suite (telos_stage2) ==="
C2_WS="$OUT_DIR/c2_ws"
rm -rf "$C2_WS"
mkdir -p "$C2_WS/modules"

cat > "$C2_WS/c2_helper.c" <<'EOF'
#include <stdint.h>
#include <stdlib.h>

typedef struct telos_arena {
    uint8_t* base;
    int64_t cap;
    int64_t offset;
} telos_arena;

int64_t c2_run_arena_cb(int64_t (*cb)(telos_arena*, int64_t), int64_t cap) {
    uint8_t* buf = (uint8_t*)malloc((size_t)cap);
    if (!buf) return -1;
    telos_arena a = { buf, cap, 0 };
    int64_t rc = cb(&a, cap);
    free(buf);
    return rc;
}

int64_t c2_ptr_mod64(const void* p) {
    return (int64_t)(((uintptr_t)p) % 64u);
}
EOF

"${CC:-cc}" -std=c11 -O2 -Wall -Wextra -Werror -c "$C2_WS/c2_helper.c" -o "$C2_WS/c2_helper.o"

cat > "$C2_WS/telos.workspace.json" <<'EOF'
{
  "schema_version": 1,
  "workspace_name": "c2_suite",
  "default_format": "sexpr",
  "modules": [
    { "name": "c2_suite", "path": "modules/c2_suite.telos" }
  ]
}
EOF

cat > "$C2_WS/modules/c2_suite.telos" <<'EOF'
(module "c2_suite"
  (ir_version 10)

  (extern "ext:abs" (c_name "abs") (params (x i32)) (ret i32) (effects ffi))
  (extern "ext:c2_run_arena_cb" (c_name "c2_run_arena_cb")
    (params (cb (fn_ptr (params (mut_ref arena) i64) (ret i64) (effects read_mem write_mem))) (cap i64))
    (ret i64) (effects ffi read_mem write_mem))
  (extern "ext:c2_ptr_mod64" (c_name "c2_ptr_mod64")
    (params (p (ref (struct "Aligned64"))))
    (ret i64) (effects ffi read_mem))

  (global "g:c2_flag" "g_c2_flag" (atomic bool) (bool false))
  (global "g:c2_drop_sum" "g_c2_drop_sum" (atomic i64) (i64 0))
  (global "g:c2_spawn_res" "g_c2_spawn_res" (atomic i64) (i64 0))

  (struct "Aligned64" (vis public) (align 64)
    (field a i64)
    (field b i64))

  (struct "DropBox" (vis private)
    (field tag i64))

  (struct "WaitState" (vis private)
    (field mtx (mutex i64))
    (field cv condvar))

  (fn "fn:set_u8_ref" (name "set_u8_ref") (export_c false) (vis private)
    (params (r (mut_ref u8)) (v u8)) (ret void) (effects write_mem)
    (body (deref_set r (var v)) (ret)))

  (fn "fn:add_ten" (name "add_ten") (export_c false) (vis private)
    (params (x i64)) (ret i64) (effects)
    (requires (gte (var x) (i64 0)) (lte (var x) (i64 1000)))
    (body (ret (add (var x) (i64 10)))))

  (fn "fn:on_drop_box" (name "on_drop_box") (export_c false) (vis private)
    (params (p (mut_ref (struct "DropBox")))) (ret void) (effects read_mem write_mem lock)
    (body
      (expr (atomic_fetch_add acq_rel (var g_c2_drop_sum) (field (deref (var p)) tag)))
      (ret)))

  (fn "fn:arena_cb" (name "arena_cb") (export_c false) (vis private)
    (params (a (mut_ref arena)) (cap i64)) (ret i64) (effects read_mem write_mem)
    (body
      (let score i64 (i64 0))
      (match (arena_alloc a u8 (i64 32) (align 64))
        (arm "Ok" s1
          (slice_set s1 (i64 0) (cast u8 (i32 41)))
          (slice_set s1 (i64 31) (cast u8 (i32 1)))
          (set score (add (cast i64 (slice_index (var s1) (i64 0)))
                          (cast i64 (slice_index (var s1) (i64 31))))))
        (arm "Err" _ (ret (i64 -1))))
      ;; OOM check: requesting more than remaining cap must return Err
      (match (arena_alloc a u8 (i64 4096) (align 64))
        (arm "Ok" _ (ret (i64 -2)))
        (arm "Err" _ (set score (add (var score) (i64 100)))))
      (ret (var score))))

  ;; Test 1: extern + global (atomic bool) + align 64 + fn_ptr/fn_addr/call_indirect
  (fn "fn:test_ffi_global_fnptr" (name "test_ffi_global_fnptr") (export_c false) (vis public)
    (params) (ret i64) (effects read_mem write_mem lock ffi)
    (body
      (let a32 i32 (call "ext:abs" (i32 -37)))
      (atomic_store release (var g_c2_flag) (bool true))
      (let fl bool (atomic_load acquire (var g_c2_flag)))
      (let bonus i64 (i64 0))
      (if (var fl) (then (set bonus (i64 5))))
      (let al (struct "Aligned64") (struct_init "Aligned64" (i64 11) (i64 22)))
      (let mod64 i64 (call "ext:c2_ptr_mod64" (borrow al)))
      (if (neq (var mod64) (i64 0)) (then (ret (i64 -1))))
      (let fp (fn_ptr (params i64) (ret i64) (effects)) (fn_addr "fn:add_ten"))
      (let r i64 (call_indirect (var fp) (i64 20)))
      ;; 37 + 5 + 11 + 22 + 30 = 105
      (ret (add (add (cast i64 (var a32)) (var bonus))
                (add (add (field (var al) a) (field (var al) b)) (var r))))))

  ;; Test 2: vec_pop/vec_clear (on (vec (vec u8)))/vec_reserve/vec_extend_slice/vec_remove/vec_borrow_mut
  ;;       + slice_eq/slice_cmp + slice_as_raw_ptr/raw_ptr_as_slice + (arena)/arena_alloc
  (fn "fn:test_vec_slice_arena" (name "test_vec_slice_arena") (export_c false) (vis public)
    (params) (ret i64) (effects read_mem write_mem alloc ffi)
    (body
      ;; Owned nested vec cleared cleanly (tests element drop in vec_clear)
      (let nested (vec (vec u8)) (vec_new (vec u8)))
      (let inner (vec u8) (vec_new u8))
      (expr (vec_extend_slice (var inner) (strz_as_slice (str_z "hi"))))
      (expr (vec_push (var nested) (var inner)))
      (vec_clear (var nested))
      (if (neq (vec_len (var nested)) (i64 0)) (then (ret (i64 -1))))

      ;; vec_reserve + vec_extend_slice + vec_borrow_mut + vec_remove + vec_pop
      (let v (vec u8) (vec_new u8))
      (expr (vec_reserve (var v) (i64 32)))
      (expr (vec_extend_slice (var v) (strz_as_slice (str_z "abcd"))))
      (if (lt (vec_len (var v)) (i64 4)) (then (ret (i64 -2))))
      (expr (call "fn:set_u8_ref" (vec_borrow_mut (var v) (i64 1)) (cast u8 (i32 66)))) ;; 'B' -> "aBcd"
      (let rm (result u8 i32) (vec_remove (var v) (i64 2))) ;; removes 'c' -> "aBd"
      (let rm_v i64 (i64 0))
      (match (var rm)
        (arm "Ok" b (set rm_v (cast i64 (var b))))
        (arm "Err" _ (ret (i64 -3))))
      (let pp (result u8 i32) (vec_pop (var v))) ;; pops 'd' -> "aB"
      (let pp_v i64 (i64 0))
      (match (var pp)
        (arm "Ok" b (set pp_v (cast i64 (var b))))
        (arm "Err" _ (ret (i64 -4))))

      ;; slice_eq / slice_cmp / slice_as_raw_ptr / raw_ptr_as_slice
      (if (not (slice_eq (vec_as_slice (var v)) (strz_as_slice (str_z "aB")))) (then (ret (i64 -5))))
      (let c_lt i32 (slice_cmp (strz_as_slice (str_z "aa")) (strz_as_slice (str_z "ab"))))
      (let c_eq i32 (slice_cmp (strz_as_slice (str_z "ab")) (strz_as_slice (str_z "ab"))))
      (let c_gt i32 (slice_cmp (strz_as_slice (str_z "ac")) (strz_as_slice (str_z "ab"))))
      (if (or (gte (var c_lt) (i32 0)) (or (neq (var c_eq) (i32 0)) (lte (var c_gt) (i32 0))))
        (then (ret (i64 -6))))
      (let rp (handle "RawBuf") (slice_as_raw_ptr (vec_as_slice (var v))))
      (let rsl (slice u8) (raw_ptr_as_slice (var rp) (vec_len (var v))))
      (if (not (slice_eq (var rsl) (strz_as_slice (str_z "aB")))) (then (ret (i64 -7))))

      ;; Arena + arena_alloc (aligned bump + OOM Err path)
      (let ar i64 (call "ext:c2_run_arena_cb" (fn_addr "fn:arena_cb") (i64 256)))
      ;; rm_v ('c' = 99) + pp_v ('d' = 100) + ar (142) = 341
      (ret (add (add (var rm_v) (var pp_v)) (var ar)))))

  ;; Test 3: atomic_new / load / store / fetch_add / fetch_sub / swap / cas
  (fn "fn:test_atomics" (name "test_atomics") (export_c false) (vis public)
    (params) (ret i64) (effects read_mem write_mem lock)
    (body
      (let a (atomic i64) (atomic_new i64 (i64 10)))
      (atomic_store release (var a) (i64 20))
      (let p1 i64 (atomic_fetch_add acq_rel (var a) (i64 15))) ;; 20 -> 35
      (let p2 i64 (atomic_fetch_sub acq_rel (var a) (i64 5)))  ;; 35 -> 30
      (let p3 i64 (atomic_swap seq_cst (var a) (i64 50)))      ;; 30 -> 50
      (let c_fail bool (atomic_cas acq_rel acquire (var a) (i64 99) (i64 1)))
      (if (var c_fail) (then (ret (i64 -1))))
      (let c_ok bool (atomic_cas acq_rel acquire (var a) (i64 50) (i64 77)))
      (if (not (var c_ok)) (then (ret (i64 -2))))
      (let fin i64 (atomic_load acquire (var a)))
      ;; 20 + 35 + 30 + 77 = 162
      (ret (add (add (var p1) (var p2)) (add (var p3) (var fin))))))

  ;; Test 4: mutex_new + with_lock including early ret verifying LIFO unlock doesn't deadlock
  (fn "fn:lock_early_ret" (name "lock_early_ret") (export_c false) (vis private)
    (params (m (ref (mutex i64)))) (ret i64) (effects read_mem write_mem lock)
    (body
      (with_lock (var m) g
        (deref_set g (add (deref (var g)) (i64 7)))
        (if (gt (deref (var g)) (i64 0))
          (then (ret (deref (var g))))))
      (ret (i64 0))))

  (fn "fn:test_mutex_early_ret" (name "test_mutex_early_ret") (export_c false) (vis public)
    (params) (ret i64) (effects read_mem write_mem alloc lock)
    (body
      (let m (mutex i64) (mutex_new i64 (i64 10)))
      (let r1 i64 (call "fn:lock_early_ret" (borrow m)))
      ;; Must not deadlock on subsequent lock after early ret!
      (let r2 i64 (i64 0))
      (with_lock (var m) g
        (deref_set g (add (deref (var g)) (i64 5)))
        (set r2 (deref (var g))))
      ;; r1 = 17, r2 = 22 -> 39
      (ret (add (var r1) (var r2)))))

  ;; Test 5: arc_new / arc_clone / arc_deref / arc_new_with_drop (last drop + overwrite drop)
  (fn "fn:test_arc_drop" (name "test_arc_drop") (export_c false) (vis public)
    (params) (ret i64) (effects read_mem write_mem alloc lock)
    (body
      (atomic_store seq_cst (var g_c2_drop_sum) (i64 0))
      (let base_v i64 (i64 0))
      (match (arc_new i64 (i64 42))
        (arm "Ok" a1
          (let a2 (arc i64) (arc_clone (var a1)))
          (set base_v (add (deref (arc_deref (var a1))) (deref (arc_deref (var a2))))))
        (arm "Err" _ (ret (i64 -1))))
      ;; Custom destructor on overwrite drop (tag 11) + scope-exit last drop (tag 29)
      (match (arc_new_with_drop (struct "DropBox") (struct_init "DropBox" (i64 11)) (fn_addr "fn:on_drop_box"))
        (arm "Ok" d1
          (match (arc_new_with_drop (struct "DropBox") (struct_init "DropBox" (i64 29)) (fn_addr "fn:on_drop_box"))
            (arm "Ok" d2
              ;; Overwriting d1 drops tag 11 immediately; scope exit drops d1 (tag 29)
              (set d1 (var d2)))
            (arm "Err" _ (ret (i64 -2)))))
        (arm "Err" _ (ret (i64 -3))))
      (let dsum i64 (atomic_load seq_cst (var g_c2_drop_sum)))
      ;; base_v (84) + dsum (40) = 124
      (ret (add (var base_v) (var dsum)))))

  ;; Test 6: condvar_new / wait / wait_timeout / notify_one + spawn/join
  ;;       + spawning void fn taking (align 64) struct and verifying 64-byte alignment + values
  (fn "fn:cv_notifier" (name "cv_notifier") (export_c false) (vis private)
    (params (ws (arc (struct "WaitState")))) (ret i64) (effects read_mem write_mem lock)
    (body
      (with_lock (field (arc_deref (var ws)) mtx) g
        (deref_set g (i64 1))
        (condvar_notify_one (field (arc_deref (var ws)) cv)))
      (ret (i64 7))))

  (fn "fn:aligned_void_worker" (name "aligned_void_worker") (export_c false) (vis private)
    (params (al (struct "Aligned64"))) (ret void) (effects read_mem write_mem lock ffi)
    (body
      (let m64 i64 (call "ext:c2_ptr_mod64" (borrow al)))
      (if (eq (var m64) (i64 0))
        (then (atomic_store release (var g_c2_spawn_res) (add (field (var al) a) (field (var al) b))))
        (else (atomic_store release (var g_c2_spawn_res) (i64 -99))))
      (ret)))

  (fn "fn:test_condvar_spawn_align" (name "test_condvar_spawn_align") (export_c false) (vis public)
    (params) (ret i64) (effects read_mem write_mem alloc lock thread ffi)
    (body
      (let ws_res (result (arc (struct "WaitState")) i32)
        (arc_new (struct "WaitState") (struct_init "WaitState" (mutex_new i64 (i64 0)) (condvar_new))))
      (let ws_v i64 (i64 0))
      (match (var ws_res)
        (arm "Ok" ws
          ;; Timeout test before anyone notifies (5ms, bounded retry against POSIX spurious wakeups)
          (with_lock (field (arc_deref (var ws)) mtx) g
            (let timed_out bool (bool false))
            (let tries i64 (i64 8))
            (while (and (not (var timed_out)) (gt (var tries) (i64 0)))
              (invariant (gte (var tries) (i64 0)))
              (decreases (var tries))
              (body
                (let woke bool (condvar_wait_timeout (field (arc_deref (var ws)) cv) (field (arc_deref (var ws)) mtx) (i64 5000000)))
                (if (not (var woke)) (then (set timed_out (bool true))))
                (set tries (sub (var tries) (i64 1)))))
            (if (not (var timed_out)) (then (ret (i64 -1)))))
          ;; Spawn notifier thread and wait on condvar until flag == 1
          (let ws_c (arc (struct "WaitState")) (arc_clone (var ws)))
          (let th1 (thread_handle i64) (spawn "fn:cv_notifier" (var ws_c)))
          (let done i64 (i64 0))
          (with_lock (field (arc_deref (var ws)) mtx) g
            (let spins i64 (i64 1000))
            (while (and (eq (deref (var g)) (i64 0)) (gt (var spins) (i64 0)))
              (invariant (gte (var spins) (i64 0)))
              (decreases (var spins))
              (body
                (condvar_wait (field (arc_deref (var ws)) cv) (field (arc_deref (var ws)) mtx))
                (set spins (sub (var spins) (i64 1)))))
            (set done (deref (var g))))
          (let j1 i64 (join th1))
          (if (neq (var done) (i64 1)) (then (ret (i64 -2))))
          (set ws_v (var j1)))
        (arm "Err" _ (ret (i64 -3))))

      ;; Spawn void fn taking (align 64) struct and verify 64-byte alignment + values
      (atomic_store release (var g_c2_spawn_res) (i64 0))
      (let th2 (thread_handle void) (spawn "fn:aligned_void_worker" (struct_init "Aligned64" (i64 31) (i64 19))))
      (expr (join th2))
      (let sres i64 (atomic_load acquire (var g_c2_spawn_res)))
      (if (or (neq (var ws_v) (i64 7)) (neq (var sres) (i64 50))) (then (ret (i64 -4))))
      ;; ws_v (7) + sres (50) = 57
      (ret (add (var ws_v) (var sres)))))

  ;; Test 7: aligned_alloc_bytes / aligned_free_bytes / clock_monotonic_ns / cpu_count / os_errno / thread_yield
  (fn "fn:test_os_mem_intrinsics" (name "test_os_mem_intrinsics") (export_c false) (vis public)
    (params) (ret i64) (effects read_mem write_mem alloc ffi io thread)
    (body
      (let p (handle "RawBuf") (aligned_alloc_bytes (u64 64) (u64 256)))
      (if (handle_is_null (var p)) (then (ret (i64 -1))))
      (let addr u64 (bitcast u64 (var p)))
      (if (neq (& (var addr) (u64 63)) (u64 0)) (then (aligned_free_bytes (var p)) (ret (i64 -2))))
      (aligned_free_bytes (var p))
      (let t0 i64 (clock_monotonic_ns))
      (thread_yield)
      (let t1 i64 (clock_monotonic_ns))
      (if (or (lte (var t0) (i64 0)) (lt (var t1) (var t0))) (then (ret (i64 -3))))
      (let cpus u32 (cpu_count))
      (if (lt (var cpus) (u32 1)) (then (ret (i64 -4))))
      (os_errno_set (i32 22))
      (let e i32 (os_errno_get))
      (ret (cast i64 (var e)))))

  (test "c2_ffi_global_fnptr"    (target "fn:test_ffi_global_fnptr")    (args) (expect (i64 105)))
  (test "c2_vec_slice_arena"     (target "fn:test_vec_slice_arena")     (args) (expect (i64 341)))
  (test "c2_atomics"             (target "fn:test_atomics")             (args) (expect (i64 162)))
  (test "c2_mutex_early_ret"     (target "fn:test_mutex_early_ret")     (args) (expect (i64 39)))
  (test "c2_arc_drop"            (target "fn:test_arc_drop")            (args) (expect (i64 124)))
  (test "c2_condvar_spawn_align" (target "fn:test_condvar_spawn_align") (args) (expect (i64 57)))
  (test "c2_os_mem_intrinsics"   (target "fn:test_os_mem_intrinsics")   (args) (expect (i64 22)))
)
EOF

"$OUT_DIR/telos_stage2" verify --dir "$C2_WS"
C2_WS_TEST_OUT="$("$OUT_DIR/telos_stage2" ws test --dir "$C2_WS" --link-obj "$C2_WS/c2_helper.o")"
printf '%s\n' "$C2_WS_TEST_OUT"
if [[ "$C2_WS_TEST_OUT" != *"ws test: 7/7 passed"* ]]; then
    echo "FAIL: expected 'ws test: 7/7 passed' in C2 ws test output" >&2
    exit 1
fi

echo "=== [C2-3/4] C2 LLVM IR Soundness Checks (telos_stage2) ==="
cat > "$OUT_DIR/c2_soundness.telos" <<'EOF'
(module "c2_soundness"
  (ir_version 10)

  (struct "Aligned64" (vis public) (align 64)
    (field x i64)
    (field y i64))

  (fn "fn:pure_arc_drop" (name "pure_arc_drop") (export_c false) (vis public)
    (params (a (arc i64))) (ret i64) (effects)
    (body (ret (i64 1))))

  (fn "fn:pure_atomic_ref" (name "pure_atomic_ref") (export_c false) (vis public)
    (params (a (ref (atomic i64)))) (ret i64) (effects)
    (body (ret (i64 2))))

  (fn "fn:aligned_worker" (name "aligned_worker") (export_c false) (vis private)
    (params (s (struct "Aligned64"))) (ret void) (effects)
    (body (ret)))

  (fn "fn:spawn_aligned64" (name "spawn_aligned64") (export_c false) (vis public)
    (params) (ret void) (effects alloc thread)
    (body
      (let th (thread_handle void) (spawn "fn:aligned_worker" (struct_init "Aligned64" (i64 1) (i64 2))))
      (expr (join th))
      (ret)))

  (fn "fn:pure_control" (name "pure_control") (export_c false) (vis public)
    (params (x i64)) (ret i64) (effects)
    (body (ret (add (var x) (i64 1))))))
EOF

rm -f "$OUT_DIR/c2_soundness.ll"
"$OUT_DIR/telos_stage2" build --input "$OUT_DIR/c2_soundness.telos" --emit-ir "$OUT_DIR/c2_soundness.ll"

C2_ARC_LINE="$(grep -E '^define .*@__telos_m[0-9]+_pure_arc_drop\(' "$OUT_DIR/c2_soundness.ll" || true)"
C2_ATOM_LINE="$(grep -E '^define .*@__telos_m[0-9]+_pure_atomic_ref\(' "$OUT_DIR/c2_soundness.ll" || true)"
C2_CTRL_LINE="$(grep -E '^define .*@__telos_m[0-9]+_pure_control\(' "$OUT_DIR/c2_soundness.ll" || true)"
C2_PKT_ALLOCA="$(awk '/^define .*@__telos_m[0-9]+_spawn_aligned64\(/{f=1} f && /alloca <\{.*align 64/{print; exit} f && /^\}/{exit}' "$OUT_DIR/c2_soundness.ll" || true)"

if [ -z "$C2_ARC_LINE" ] || [ -z "$C2_ATOM_LINE" ] || [ -z "$C2_CTRL_LINE" ] || \
   [[ "$C2_ARC_LINE" == *$'\n'* ]] || [[ "$C2_ATOM_LINE" == *$'\n'* ]] || [[ "$C2_CTRL_LINE" == *$'\n'* ]]; then
    echo "FAIL: could not uniquely locate C2 soundness test functions in $OUT_DIR/c2_soundness.ll" >&2
    exit 1
fi
if [[ "$C2_ARC_LINE" == *"memory(none)"* ]]; then
    echo "FAIL: pure_arc_drop erroneously emitted memory(none): $C2_ARC_LINE" >&2
    exit 1
fi
if [[ "$C2_ATOM_LINE" == *"memory(none)"* ]] || [[ "$C2_ATOM_LINE" == *"readonly"* ]]; then
    echo "FAIL: pure_atomic_ref erroneously emitted readonly/memory(none): $C2_ATOM_LINE" >&2
    exit 1
fi
if [ -z "$C2_PKT_ALLOCA" ]; then
    echo "FAIL: spawn_aligned64 missing explicit align 64 on packed spawn packet alloca in $OUT_DIR/c2_soundness.ll" >&2
    exit 1
fi
if [[ "$C2_CTRL_LINE" != *"memory(none)"* ]]; then
    echo "FAIL: pure_control missing expected memory(none) sanity attribute: $C2_CTRL_LINE" >&2
    exit 1
fi
echo "OK: pure_arc_drop omits memory(none); pure_atomic_ref omits readonly/memory(none); spawn_aligned64 emits align 64 packet alloca; pure_control retains memory(none)"

echo "=== [C2-4/4] Stage-0 vs Stage-2 C2 Differential Execution Test (-O0 and -O2) ==="
C2_DIFF_WS="$OUT_DIR/c2_diff_ws"
rm -rf "$C2_DIFF_WS"
mkdir -p "$C2_DIFF_WS/modules"

cat > "$C2_DIFF_WS/telos.workspace.json" <<'EOF'
{
  "schema_version": 1,
  "workspace_name": "c2_diff_test",
  "default_format": "sexpr",
  "modules": [
    { "name": "c2_diff_app", "path": "modules/c2_diff_app.telos" }
  ]
}
EOF

cat > "$C2_DIFF_WS/modules/c2_diff_app.telos" <<'EOF'
(module "c2_diff_app"
  (ir_version 10)

  (global "g:diff_drop" "g_c2_diff_drop" (atomic i64) (i64 0))

  (struct "Pad64" (vis public) (align 64)
    (field a i64)
    (field b i64))

  (struct "DropVal" (vis private)
    (field n i64))

  (struct "SyncBox" (vis private)
    (field mtx (mutex i64))
    (field cv condvar)
    (field flag (atomic i64)))

  (fn "fn:on_drop_val" (name "on_drop_val") (export_c false) (vis private)
    (params (p (mut_ref (struct "DropVal")))) (ret void) (effects read_mem write_mem lock)
    (body
      (expr (atomic_fetch_add acq_rel (var g_c2_diff_drop) (field (deref (var p)) n)))
      (ret)))

  (fn "fn:worker" (name "worker") (export_c false) (vis private)
    (params (sb (arc (struct "SyncBox"))) (pad (struct "Pad64")))
    (ret i64) (effects read_mem write_mem lock)
    (body
      (let ok bool (atomic_cas acq_rel acquire (field (arc_deref (var sb)) flag) (i64 1) (i64 2)))
      (let add_v i64 (i64 0))
      (if (var ok) (then (set add_v (add (field (var pad) a) (field (var pad) b)))))
      (with_lock (field (arc_deref (var sb)) mtx) g
        (if (and (var ok) (neq (var add_v) (i64 0)))
          (then (deref_set g (add (i64 10) (var add_v))))
          (else (deref_set g (i64 -1))))
        (condvar_notify_one (field (arc_deref (var sb)) cv)))
      (ret (var add_v))))

  (fn "fn:main" (name "main") (export_c true) (vis public)
    (params) (ret i32) (effects read_mem write_mem alloc lock thread)
    (body
      (atomic_store seq_cst (var g_c2_diff_drop) (i64 0))
      ;; arc_new_with_drop contributes 19 on scope drop
      (match (arc_new_with_drop (struct "DropVal") (struct_init "DropVal" (i64 19)) (fn_addr "fn:on_drop_val"))
        (arm "Ok" _d)
        (arm "Err" _ (ret (i32 1))))
      ;; SyncBox with align 64 Pad64 + atomic_cas + with_lock + condvar + spawn/join
      (let sb_res (result (arc (struct "SyncBox")) i32)
        (arc_new (struct "SyncBox")
          (struct_init "SyncBox" (mutex_new i64 (i64 0)) (condvar_new) (atomic_new i64 (i64 1)))))
      (let mtx_val i64 (i64 0))
      (let w_ret i64 (i64 0))
      (match (var sb_res)
        (arm "Ok" sb
          (let sbc (arc (struct "SyncBox")) (arc_clone (var sb)))
          (let th (thread_handle i64) (spawn "fn:worker" (var sbc) (struct_init "Pad64" (i64 13) (i64 17))))
          (with_lock (field (arc_deref (var sb)) mtx) g
            (let spins i64 (i64 1000))
            (while (and (eq (deref (var g)) (i64 0)) (gt (var spins) (i64 0)))
              (invariant (gte (var spins) (i64 0)))
              (decreases (var spins))
              (body
                (condvar_wait (field (arc_deref (var sb)) cv) (field (arc_deref (var sb)) mtx))
                (set spins (sub (var spins) (i64 1)))))
            (set mtx_val (deref (var g))))
          (set w_ret (join th)))
        (arm "Err" _ (ret (i32 2))))
      (let dropped i64 (atomic_load seq_cst (var g_c2_diff_drop)))
      (if (or (neq (var dropped) (i64 19)) (or (neq (var mtx_val) (i64 40)) (neq (var w_ret) (i64 30))))
        (then (ret (i32 3))))
      ;; dropped (19) + mtx_val (10 + 30 = 40) + w_ret (30) = 89
      (ret (cast i32 (add (add (var dropped) (var mtx_val)) (var w_ret))))))
)
EOF

"$OUT_DIR/telos_stage2" verify --dir "$C2_DIFF_WS"
for OPT_FLAG in -O0 -O2; do
    "$TELOS_STAGE0" ws build --dir "$C2_DIFF_WS" "$OPT_FLAG" --emit-exe "$OUT_DIR/c2_diff_stage0_${OPT_FLAG#-}"
    "$OUT_DIR/telos_stage2" ws build --dir "$C2_DIFF_WS" "$OPT_FLAG" --emit-exe "$OUT_DIR/c2_diff_stage2_${OPT_FLAG#-}"
    set +e
    "$OUT_DIR/c2_diff_stage0_${OPT_FLAG#-}"
    RC_C2_STAGE0=$?
    "$OUT_DIR/c2_diff_stage2_${OPT_FLAG#-}"
    RC_C2_STAGE2=$?
    set -e
    echo "C2 differential ($OPT_FLAG) exit codes: stage0=$RC_C2_STAGE0 stage2=$RC_C2_STAGE2 (expected 89)"
    if [ "$RC_C2_STAGE0" -ne 89 ] || [ "$RC_C2_STAGE2" -ne 89 ]; then
        echo "FAIL: C2 differential ($OPT_FLAG) exit code mismatch (stage0=$RC_C2_STAGE0, stage2=$RC_C2_STAGE2, expected 89)" >&2
        exit 1
    fi
done

echo "=== [C3A-1/3] Persistent Z3 Proof Cache, Bit-for-Bit .o Object Cache, --no-cache, --cpu native Guard, Torn-WAL & Fail-Closed SAT Non-Caching ==="
C3A_CACHE_WS="$OUT_DIR/c3a_cache_ws"
rm -rf "$C3A_CACHE_WS"
mkdir -p "$C3A_CACHE_WS/modules"

cat > "$C3A_CACHE_WS/telos.workspace.json" <<'EOF'
{
  "schema_version": 1,
  "workspace_name": "c3a_cache_ws",
  "default_format": "sexpr",
  "modules": [
    { "name": "mod_a", "path": "modules/mod_a.telos" },
    { "name": "mod_b", "path": "modules/mod_b.telos" }
  ]
}
EOF

cat > "$C3A_CACHE_WS/modules/mod_a.telos" <<'EOF'
(module "mod_a"
  (ir_version 10)
  (fn "fn:sum_u8" (name "sum_u8") (export_c false) (vis public)
    (params (s (slice u8)))
    (ret i64)
    (effects read_mem)
    (requires (lte (slice_len (var s)) (i64 512)))
    (ensures (gte (var result) (i64 0)) (lte (var result) (i64 130560)))
    (body
      (let n i64 (slice_len (var s)))
      (let i i64 (i64 0))
      (let acc i64 (i64 0))
      (while (lt (var i) (var n))
        (invariant (gte (var i) (i64 0))
                   (lte (var i) (var n))
                   (gte (var acc) (i64 0))
                   (lte (var acc) (mul (var i) (i64 255))))
        (decreases (sub (var n) (var i)))
        (body
          (let b i64 (cast i64 (slice_index (var s) (var i))))
          (set acc (add (var acc) (var b)))
          (set i (add (var i) (i64 1)))))
      (ret (var acc))))
)
EOF

cat > "$C3A_CACHE_WS/modules/mod_b.telos" <<'EOF'
(module "mod_b"
  (ir_version 10)
  (import "mod_a" (as "a"))
  (fn "fn:weighted_sum" (name "weighted_sum") (export_c true) (vis public)
    (params (s (slice u8)) (bias i64))
    (ret i64)
    (effects read_mem)
    (requires (lte (slice_len (var s)) (i64 512))
              (gte (var bias) (i64 0))
              (lte (var bias) (i64 1000)))
    (ensures (gte (var result) (var bias)))
    (body
      (let base i64 (call "a::fn:sum_u8" (var s)))
      (let n i64 (slice_len (var s)))
      (let bonus i64 (i64 0))
      (let i i64 (i64 0))
      (while (lt (var i) (var n))
        (invariant (gte (var i) (i64 0))
                   (lte (var i) (var n))
                   (gte (var bonus) (i64 0))
                   (lte (var bonus) (var i)))
        (decreases (sub (var n) (var i)))
        (body
          (let b u8 (slice_index (var s) (var i)))
          (if (gt (var b) (cast u8 (i32 0)))
            (then (set bonus (add (var bonus) (i64 1)))))
          (set i (add (var i) (i64 1)))))
      (ret (add (add (var base) (var bonus)) (var bias)))))
)
EOF

c3a_assert_json() {
    local label="$1"
    local json_str="$2"
    local expr="$3"
    python3 - "$label" "$json_str" "$expr" <<'PY'
import json, sys
label, raw, expr = sys.argv[1], sys.argv[2], sys.argv[3]
try:
    d = json.loads(raw)
except Exception as e:
    sys.stderr.write(f"FAIL [{label}]: invalid JSON ({e}): {raw!r}\n")
    sys.exit(1)
if not eval(expr, {"__builtins__": {}}, {"d": d}):
    sys.stderr.write(f"FAIL [{label}]: assertion failed ({expr}) on {d!r}\n")
    sys.exit(1)
PY
}

# 1. Cold ws build
rm -f "$OUT_DIR/c3a_cold.o" "$OUT_DIR/c3a_warm.o" "$OUT_DIR/c3a_nocache.o" \
      "$OUT_DIR/c3a_native.o" "$OUT_DIR/c3a_healed.o" "$OUT_DIR/c3a_healed2.o"
C3A_COLD_JSON="$("$OUT_DIR/telos_stage2" ws build --dir "$C3A_CACHE_WS" -O2 --emit-obj "$OUT_DIR/c3a_cold.o")"
echo "C3A cold build: $C3A_COLD_JSON"
c3a_assert_json "cold build" "$C3A_COLD_JSON" \
    "d['ok'] is True and d['proof_cache_misses'] > 0 and d['obj_cache_hit'] is False"
if [ ! -s "$C3A_CACHE_WS/.telos_ws/cache.wal" ]; then
    echo "FAIL: cold build did not create non-empty .telos_ws/cache.wal" >&2
    exit 1
fi
C3A_OBJ_FILES=( "$C3A_CACHE_WS/.telos_ws/obj/"*.o )
if [ "${#C3A_OBJ_FILES[@]}" -ne 1 ] || [ ! -s "${C3A_OBJ_FILES[0]}" ]; then
    echo "FAIL: expected exactly 1 cached .o in .telos_ws/obj/, found ${#C3A_OBJ_FILES[@]}" >&2
    exit 1
fi
SHA_C3A_COLD="$(sha256sum "$OUT_DIR/c3a_cold.o" | awk '{print $1}')"

# 2. Warm ws build (100% proof hits + obj cache hit + bit-for-bit identical .o)
C3A_WARM_JSON="$("$OUT_DIR/telos_stage2" ws build --dir "$C3A_CACHE_WS" -O2 --emit-obj "$OUT_DIR/c3a_warm.o")"
echo "C3A warm build: $C3A_WARM_JSON"
c3a_assert_json "warm build" "$C3A_WARM_JSON" \
    "d['ok'] is True and d['proof_cache_misses'] == 0 and d['proof_cache_hits'] > 0 and d['obj_cache_hit'] is True"
SHA_C3A_WARM="$(sha256sum "$OUT_DIR/c3a_warm.o" | awk '{print $1}')"
if [ "$SHA_C3A_COLD" != "$SHA_C3A_WARM" ] || ! cmp -s "$OUT_DIR/c3a_cold.o" "$OUT_DIR/c3a_warm.o"; then
    echo "FAIL: warm cached .o differs from cold .o ($SHA_C3A_COLD vs $SHA_C3A_WARM)" >&2
    exit 1
fi
echo "OK: cold == warm .o bit-for-bit ($SHA_C3A_COLD)"

# 3. --no-cache bypass (0 proof hits, misses > 0, obj_cache_hit == false, identical .o)
C3A_NC_JSON="$("$OUT_DIR/telos_stage2" ws build --dir "$C3A_CACHE_WS" --no-cache -O2 --emit-obj "$OUT_DIR/c3a_nocache.o")"
echo "C3A --no-cache build: $C3A_NC_JSON"
c3a_assert_json "--no-cache build" "$C3A_NC_JSON" \
    "d['ok'] is True and d['proof_cache_hits'] == 0 and d['proof_cache_misses'] > 0 and d['obj_cache_hit'] is False"
SHA_C3A_NC="$(sha256sum "$OUT_DIR/c3a_nocache.o" | awk '{print $1}')"
if [ "$SHA_C3A_COLD" != "$SHA_C3A_NC" ] || ! cmp -s "$OUT_DIR/c3a_cold.o" "$OUT_DIR/c3a_nocache.o"; then
    echo "FAIL: --no-cache .o differs from cold .o ($SHA_C3A_COLD vs $SHA_C3A_NC)" >&2
    exit 1
fi

# 4. --cpu native fail-closed obj-cache bypass (both runs obj_cache_hit == false, proof_cache_misses == 0)
C3A_NAT1_JSON="$("$OUT_DIR/telos_stage2" ws build --dir "$C3A_CACHE_WS" -O2 --cpu native --emit-obj "$OUT_DIR/c3a_native.o")"
C3A_NAT2_JSON="$("$OUT_DIR/telos_stage2" ws build --dir "$C3A_CACHE_WS" -O2 --cpu native --emit-obj "$OUT_DIR/c3a_native.o")"
echo "C3A --cpu native run 1: $C3A_NAT1_JSON"
echo "C3A --cpu native run 2: $C3A_NAT2_JSON"
c3a_assert_json "--cpu native run 1" "$C3A_NAT1_JSON" \
    "d['ok'] is True and d['obj_cache_hit'] is False and d['proof_cache_misses'] == 0 and d['proof_cache_hits'] > 0"
c3a_assert_json "--cpu native run 2" "$C3A_NAT2_JSON" \
    "d['ok'] is True and d['obj_cache_hit'] is False and d['proof_cache_misses'] == 0 and d['proof_cache_hits'] > 0"

# 5. Corrupt .telos_ws/obj/*.o self-healing
C3A_CACHED_OBJ="${C3A_OBJ_FILES[0]}"
python3 - "$C3A_CACHED_OBJ" <<'PY'
import sys
p = sys.argv[1]
with open(p, "r+b") as f:
    b = f.read(1)
    assert len(b) == 1
    f.seek(0)
    f.write(bytes([b[0] ^ 0xFF]))
PY
C3A_HEAL1_JSON="$("$OUT_DIR/telos_stage2" ws build --dir "$C3A_CACHE_WS" -O2 --emit-obj "$OUT_DIR/c3a_healed.o")"
echo "C3A corrupt-obj heal run 1: $C3A_HEAL1_JSON"
c3a_assert_json "corrupt-obj heal run 1" "$C3A_HEAL1_JSON" \
    "d['ok'] is True and d['obj_cache_hit'] is False and d['proof_cache_misses'] == 0"
SHA_C3A_HEAL1="$(sha256sum "$OUT_DIR/c3a_healed.o" | awk '{print $1}')"
if [ "$SHA_C3A_COLD" != "$SHA_C3A_HEAL1" ] || ! cmp -s "$OUT_DIR/c3a_cold.o" "$OUT_DIR/c3a_healed.o"; then
    echo "FAIL: healed .o differs from cold .o ($SHA_C3A_COLD vs $SHA_C3A_HEAL1)" >&2
    exit 1
fi
C3A_HEAL2_JSON="$("$OUT_DIR/telos_stage2" ws build --dir "$C3A_CACHE_WS" -O2 --emit-obj "$OUT_DIR/c3a_healed2.o")"
echo "C3A corrupt-obj heal run 2: $C3A_HEAL2_JSON"
c3a_assert_json "corrupt-obj heal run 2" "$C3A_HEAL2_JSON" \
    "d['ok'] is True and d['obj_cache_hit'] is True and d['proof_cache_misses'] == 0"
if ! cmp -s "$OUT_DIR/c3a_cold.o" "$OUT_DIR/c3a_healed2.o"; then
    echo "FAIL: post-heal warm .o differs from cold .o" >&2
    exit 1
fi
echo "OK: corrupt .o detected fail-safe, re-emitted identically, and healed cache"

# 6. Torn-WAL crash recovery
C3A_WAL="$C3A_CACHE_WS/.telos_ws/cache.wal"
printf 'TORN_GARBAGE!' >> "$C3A_WAL"
WAL_TORN_SIZE="$(stat -c %s "$C3A_WAL")"
C3A_TORN_JSON="$("$OUT_DIR/telos_stage2" ws verify --dir "$C3A_CACHE_WS")"
echo "C3A torn-WAL verify: $C3A_TORN_JSON"
c3a_assert_json "torn-WAL verify" "$C3A_TORN_JSON" \
    "d['ok'] is True and d['proof_cache_misses'] == 0 and d['proof_cache_hits'] > 0"
WAL_RECOV_SIZE="$(stat -c %s "$C3A_WAL")"
if [ "$WAL_RECOV_SIZE" -ge "$WAL_TORN_SIZE" ]; then
    echo "FAIL: expected compacted WAL size ($WAL_RECOV_SIZE) < torn size ($WAL_TORN_SIZE)" >&2
    exit 1
fi
python3 - "$C3A_WAL" <<'PY'
import struct, sys, zlib
data = open(sys.argv[1], "rb").read()
assert b"TORN_GARBAGE!" not in data, "torn tail garbage still present in WAL!"
pos = 0
recs = 0
while pos < len(data):
    assert len(data) - pos >= 16, f"truncated WAL header at {pos}/{len(data)}"
    crc, op, klen, vlen = struct.unpack_from("<IIII", data, pos)
    assert op in (1, 2), f"invalid WAL op {op} at {pos}"
    end = pos + 16 + klen + vlen
    assert end <= len(data), f"truncated WAL payload at {pos}: end={end} > {len(data)}"
    calc = zlib.crc32(data[pos + 4 : pos + 8] + data[pos + 16 : end]) & 0xFFFFFFFF
    assert calc == crc, f"CRC mismatch at {pos}: {calc:#x} != {crc:#x}"
    pos = end
    recs += 1
assert pos == len(data) and recs > 0
print(f"OK: WAL recovered and compacted cleanly ({recs} valid CRC32 records, {len(data)} bytes)")
PY

# 7. Fail-closed SAT non-caching
C3A_BAD_WS="$OUT_DIR/c3a_bad_ws"
rm -rf "$C3A_BAD_WS"
mkdir -p "$C3A_BAD_WS/modules"

cat > "$C3A_BAD_WS/telos.workspace.json" <<'EOF'
{
  "schema_version": 1,
  "workspace_name": "c3a_bad_ws",
  "default_format": "sexpr",
  "modules": [
    { "name": "bad_mod", "path": "modules/bad_mod.telos" }
  ]
}
EOF

cat > "$C3A_BAD_WS/modules/bad_mod.telos" <<'EOF'
(module "bad_mod"
  (ir_version 10)
  (fn "fn:good_inc" (name "good_inc") (export_c false) (vis public)
    (params (x i64))
    (ret i64)
    (effects)
    (requires (gte (var x) (i64 0)) (lte (var x) (i64 1000)))
    (ensures (gt (var result) (var x)))
    (body (ret (add (var x) (i64 1)))))
  (fn "fn:bad_oob" (name "bad_oob") (export_c false) (vis public)
    (params (s (slice u8)))
    (ret u8)
    (effects read_mem)
    (body (ret (slice_index (var s) (slice_len (var s))))))
)
EOF

set +e
BAD_OUT_1="$("$OUT_DIR/telos_stage2" ws verify --dir "$C3A_BAD_WS" 2>&1)"
BAD_RC_1=$?
set -e
if [ "$BAD_RC_1" -ne 2 ] || [[ "$BAD_OUT_1" != *"[vc=slice_oob]"* ]]; then
    echo "FAIL: SAT run 1 expected rc=2 and [vc=slice_oob], got rc=$BAD_RC_1: $BAD_OUT_1" >&2
    exit 1
fi
if [ ! -s "$C3A_BAD_WS/.telos_ws/cache.wal" ]; then
    echo "FAIL: SAT run 1 did not persist valid fn proof to cache.wal" >&2
    exit 1
fi
BAD_WAL_SZ_1="$(stat -c %s "$C3A_BAD_WS/.telos_ws/cache.wal")"

set +e
BAD_OUT_2="$("$OUT_DIR/telos_stage2" ws verify --dir "$C3A_BAD_WS" 2>&1)"
BAD_RC_2=$?
set -e
if [ "$BAD_RC_2" -ne 2 ] || [[ "$BAD_OUT_2" != *"[vc=slice_oob]"* ]]; then
    echo "FAIL: SAT run 2 expected rc=2 and [vc=slice_oob], got rc=$BAD_RC_2: $BAD_OUT_2" >&2
    exit 1
fi
BAD_WAL_SZ_2="$(stat -c %s "$C3A_BAD_WS/.telos_ws/cache.wal")"
if [ "$BAD_WAL_SZ_1" -ne "$BAD_WAL_SZ_2" ]; then
    echo "FAIL: SAT run 2 mutated cache.wal size ($BAD_WAL_SZ_1 -> $BAD_WAL_SZ_2)" >&2
    exit 1
fi
echo "OK: fail-closed SAT non-caching verified (rc=2 both runs, valid proof persisted at $BAD_WAL_SZ_1 bytes)"

echo "=== [C3A-2/3] Pure-Telos SHA-256 / CRC32-IEEE Unit Verification ==="
C3A_CRYPTO_WS="$OUT_DIR/c3a_crypto_ws"
rm -rf "$C3A_CRYPTO_WS"
mkdir -p "$C3A_CRYPTO_WS/modules"
cp "$SELF_DIR/modules/telos_sh_buf.telos" "$C3A_CRYPTO_WS/modules/"
cp "$SELF_DIR/modules/telos_sh_hash.telos" "$C3A_CRYPTO_WS/modules/"

cat > "$C3A_CRYPTO_WS/telos.workspace.json" <<'EOF'
{
  "schema_version": 1,
  "workspace_name": "c3a_crypto_ws",
  "default_format": "sexpr",
  "modules": [
    { "name": "telos_sh_buf", "path": "modules/telos_sh_buf.telos" },
    { "name": "telos_sh_hash", "path": "modules/telos_sh_hash.telos" },
    { "name": "c3a_hash_test", "path": "modules/c3a_hash_test.telos" }
  ]
}
EOF

cat > "$C3A_CRYPTO_WS/modules/c3a_hash_test.telos" <<'EOF'
(module "c3a_hash_test"
  (ir_version 10)
  (import "telos_sh_buf" (as "buf"))
  (import "telos_sh_hash" (as "hash"))

  (fn "fn:test_sha256_empty" (name "test_sha256_empty") (export_c false) (vis public)
    (params) (ret i64) (effects read_mem write_mem alloc)
    (body
      (let emp (vec u8) (vec_new u8))
      (let out (vec u8) (vec_new u8))
      (expr (call "hash::fn:sha256_hex" (vec_as_slice (var emp)) (borrow_mut out)))
      (if (slice_eq (vec_as_slice (var out))
            (strz_as_slice (str_z "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855")))
        (then (ret (i64 1)))
        (else (ret (i64 0))))))

  (fn "fn:test_sha256_abc" (name "test_sha256_abc") (export_c false) (vis public)
    (params) (ret i64) (effects read_mem write_mem alloc)
    (body
      (let out (vec u8) (vec_new u8))
      (expr (call "hash::fn:sha256_hex" (strz_as_slice (str_z "abc")) (borrow_mut out)))
      (if (slice_eq (vec_as_slice (var out))
            (strz_as_slice (str_z "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")))
        (then (ret (i64 1)))
        (else (ret (i64 0))))))

  (fn "fn:test_sha256_448bit" (name "test_sha256_448bit") (export_c false) (vis public)
    (params) (ret i64) (effects read_mem write_mem alloc)
    (body
      (let out (vec u8) (vec_new u8))
      (expr (call "hash::fn:sha256_hex"
        (strz_as_slice (str_z "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"))
        (borrow_mut out)))
      (if (slice_eq (vec_as_slice (var out))
            (strz_as_slice (str_z "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1")))
        (then (ret (i64 1)))
        (else (ret (i64 0))))))

  (fn "fn:test_sha256_2_hex" (name "test_sha256_2_hex") (export_c false) (vis public)
    (params) (ret i64) (effects read_mem write_mem alloc)
    (body
      (let out1 (vec u8) (vec_new u8))
      (expr (call "hash::fn:sha256_2_hex"
        (strz_as_slice (str_z "abcdbcdecdefdefgefghfghighijhijk"))
        (strz_as_slice (str_z "ijkljklmklmnlmnomnopnopq"))
        (borrow_mut out1)))
      (let out2 (vec u8) (vec_new u8))
      (expr (call "hash::fn:sha256_2_hex"
        (strz_as_slice (str_z "ab"))
        (strz_as_slice (str_z "c"))
        (borrow_mut out2)))
      (if (and (slice_eq (vec_as_slice (var out1))
                 (strz_as_slice (str_z "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1")))
               (slice_eq (vec_as_slice (var out2))
                 (strz_as_slice (str_z "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"))))
        (then (ret (i64 1)))
        (else (ret (i64 0))))))

  (fn "fn:test_crc32_ieee" (name "test_crc32_ieee") (export_c false) (vis public)
    (params) (ret u32) (effects read_mem)
    (body
      (ret (call "hash::fn:crc32_ieee" (strz_as_slice (str_z "123456789"))))))

  (fn "fn:test_wal_record_crc32" (name "test_wal_record_crc32") (export_c false) (vis public)
    (params) (ret u32) (effects read_mem)
    (body
      (ret (call "hash::fn:wal_record_crc32" (u32 1) (strz_as_slice (str_z "k")) (strz_as_slice (str_z "v"))))))

  (test "c3a_sha256_empty"     (target "fn:test_sha256_empty")     (args) (expect (i64 1)))
  (test "c3a_sha256_abc"       (target "fn:test_sha256_abc")       (args) (expect (i64 1)))
  (test "c3a_sha256_448bit"    (target "fn:test_sha256_448bit")    (args) (expect (i64 1)))
  (test "c3a_sha256_2_hex"     (target "fn:test_sha256_2_hex")     (args) (expect (i64 1)))
  (test "c3a_crc32_ieee"       (target "fn:test_crc32_ieee")       (args) (expect (u32 3421780262)))
  (test "c3a_wal_record_crc32" (target "fn:test_wal_record_crc32") (args) (expect (u32 1173427299)))
)
EOF

C3A_CRYPTO_OUT="$("$OUT_DIR/telos_stage2" ws test --dir "$C3A_CRYPTO_WS")"
printf '%s\n' "$C3A_CRYPTO_OUT"
if [[ "$C3A_CRYPTO_OUT" != *"ws test: 6/6 passed"* ]]; then
    echo "FAIL: expected 'ws test: 6/6 passed' in C3A crypto ws test output" >&2
    exit 1
fi

echo "=== [C3A-3/3] Workspace CLI Lifecycle (ws init, ws status, ws sync [--rebuild], ws lock [--check]) ==="
C3A_CLI_ROOT="$OUT_DIR/c3a_cli_ws"
C3A_CLI_DIR="$C3A_CLI_ROOT/demo"
rm -rf "$C3A_CLI_ROOT"

# 1. ws init
C3A_INIT_JSON="$("$OUT_DIR/telos_stage2" ws init --dir "$C3A_CLI_DIR" --name demo_ws)"
echo "C3A ws init: $C3A_INIT_JSON"
c3a_assert_json "ws init" "$C3A_INIT_JSON" \
    "d['ok'] is True and d['command'] == 'ws init' and d['workspace_name'] == 'demo_ws'"

# 2. Duplicate ws init -> rejected (rc=1)
set +e
"$OUT_DIR/telos_stage2" ws init --dir "$C3A_CLI_DIR" --name demo_ws >/dev/null 2>&1
DUP_INIT_RC=$?
set -e
if [ "$DUP_INIT_RC" -ne 1 ]; then
    echo "FAIL: duplicate ws init expected rc=1, got rc=$DUP_INIT_RC" >&2
    exit 1
fi
echo "OK: duplicate ws init rejected (rc=1)"

# 3. ws status before any verify/test -> unindexed, .telos_ws NOT created
C3A_ST1_JSON="$("$OUT_DIR/telos_stage2" ws status --dir "$C3A_CLI_DIR")"
echo "C3A ws status (initial): $C3A_ST1_JSON"
c3a_assert_json "ws status initial" "$C3A_ST1_JSON" \
    "d['ok'] is True and d['dirty_modules'] == 1 and d['modules'][0]['status'] == 'unindexed'"
if [ -e "$C3A_CLI_DIR/.telos_ws" ]; then
    echo "FAIL: read-only ws status erroneously created .telos_ws/" >&2
    exit 1
fi

# 4. ws test -> 1/1 passed; ws status -> clean, proof_cache_entries > 0
C3A_DEMO_TEST="$("$OUT_DIR/telos_stage2" ws test --dir "$C3A_CLI_DIR")"
printf '%s\n' "$C3A_DEMO_TEST"
if [[ "$C3A_DEMO_TEST" != *"ws test: 1/1 passed"* ]]; then
    echo "FAIL: expected 'ws test: 1/1 passed' on ws init starter workspace" >&2
    exit 1
fi
C3A_ST2_JSON="$("$OUT_DIR/telos_stage2" ws status --dir "$C3A_CLI_DIR")"
echo "C3A ws status (after ws test): $C3A_ST2_JSON"
c3a_assert_json "ws status clean" "$C3A_ST2_JSON" \
    "d['ok'] is True and d['dirty_modules'] == 0 and d['modules'][0]['status'] == 'clean' and d['proof_cache_entries'] > 0"

# 5. ws lock -> telos.lock.json; ws lock --check -> in_sync:true
C3A_LK1_JSON="$("$OUT_DIR/telos_stage2" ws lock --dir "$C3A_CLI_DIR")"
echo "C3A ws lock: $C3A_LK1_JSON"
c3a_assert_json "ws lock" "$C3A_LK1_JSON" "d['ok'] is True and d['modules'] == 1"
if [ ! -s "$C3A_CLI_DIR/telos.lock.json" ]; then
    echo "FAIL: ws lock did not create telos.lock.json" >&2
    exit 1
fi
C3A_LKC1_JSON="$("$OUT_DIR/telos_stage2" ws lock --dir "$C3A_CLI_DIR" --check)"
echo "C3A ws lock --check (in sync): $C3A_LKC1_JSON"
c3a_assert_json "ws lock --check ok" "$C3A_LKC1_JSON" "d['ok'] is True and d['in_sync'] is True"

# 6. Mutate modules/demo_ws.telos -> ws status dirty, ws lock --check rejected (rc=1, in_sync:false)
printf '\n;; mutated for C3A drift test\n' >> "$C3A_CLI_DIR/modules/demo_ws.telos"
cp "$C3A_CLI_DIR/modules/demo_ws.telos" "$C3A_CLI_ROOT/demo_ws.valid.telos"
C3A_ST3_JSON="$("$OUT_DIR/telos_stage2" ws status --dir "$C3A_CLI_DIR")"
echo "C3A ws status (mutated): $C3A_ST3_JSON"
c3a_assert_json "ws status dirty" "$C3A_ST3_JSON" \
    "d['ok'] is True and d['dirty_modules'] == 1 and d['modules'][0]['status'] == 'dirty'"
set +e
C3A_LKC2_JSON="$("$OUT_DIR/telos_stage2" ws lock --dir "$C3A_CLI_DIR" --check)"
C3A_LKC2_RC=$?
set -e
echo "C3A ws lock --check (drifted rc=$C3A_LKC2_RC): $C3A_LKC2_JSON"
if [ "$C3A_LKC2_RC" -ne 1 ]; then
    echo "FAIL: drifted ws lock --check expected rc=1, got rc=$C3A_LKC2_RC" >&2
    exit 1
fi
c3a_assert_json "ws lock --check drift" "$C3A_LKC2_JSON" "d['ok'] is False and d['in_sync'] is False"

# 6b. Incremental ws sync (without --rebuild) reuses cached proofs and clears dirty status
C3A_INC_SYNC_JSON="$("$OUT_DIR/telos_stage2" ws sync --dir "$C3A_CLI_DIR")"
echo "C3A ws sync (incremental): $C3A_INC_SYNC_JSON"
c3a_assert_json "ws sync incremental" "$C3A_INC_SYNC_JSON" \
    "d['ok'] is True and d['rebuilt'] is False and d['proof_cache_hits'] >= 3 and d['proof_cache_misses'] == 0"
C3A_ST3B_JSON="$("$OUT_DIR/telos_stage2" ws status --dir "$C3A_CLI_DIR")"
echo "C3A ws status (post incremental sync): $C3A_ST3B_JSON"
c3a_assert_json "ws status post-inc-sync" "$C3A_ST3B_JSON" \
    "d['ok'] is True and d['dirty_modules'] == 0 and d['modules'][0]['status'] == 'clean'"

# 7. Break VC temporarily -> ws sync --rebuild MUST fail (rc=2, [vc=slice_oob]) AND leave existing cache.wal SHA-256 bit-for-bit untouched
WAL_PRE_REBUILD_SHA="$(sha256sum "$C3A_CLI_DIR/.telos_ws/cache.wal" | awk '{print $1}')"
cat > "$C3A_CLI_DIR/modules/demo_ws.telos" <<'EOF'
(module "demo_ws"
  (ir_version 10)
  (fn "fn:broken_oob" (name "broken_oob") (export_c false) (vis public)
    (params (s (slice u8))) (ret u8) (effects read_mem)
    (body (ret (slice_index (var s) (slice_len (var s))))))
)
EOF
set +e
BROKEN_SYNC_OUT="$("$OUT_DIR/telos_stage2" ws sync --dir "$C3A_CLI_DIR" --rebuild 2>&1)"
BROKEN_SYNC_RC=$?
set -e
if [ "$BROKEN_SYNC_RC" -ne 2 ] || [[ "$BROKEN_SYNC_OUT" != *"[vc=slice_oob]"* ]]; then
    echo "FAIL: ws sync --rebuild expected rc=2 + [vc=slice_oob], got rc=$BROKEN_SYNC_RC: $BROKEN_SYNC_OUT" >&2
    exit 1
fi
WAL_POST_BROKEN_SHA="$(sha256sum "$C3A_CLI_DIR/.telos_ws/cache.wal" | awk '{print $1}')"
if [ "$WAL_PRE_REBUILD_SHA" != "$WAL_POST_BROKEN_SHA" ]; then
    echo "FAIL: failed ws sync --rebuild mutated existing cache.wal ($WAL_PRE_REBUILD_SHA -> $WAL_POST_BROKEN_SHA)" >&2
    exit 1
fi
echo "OK: failed ws sync --rebuild (rc=$BROKEN_SYNC_RC, matched '[vc=slice_oob]') left existing cache.wal untouched ($WAL_PRE_REBUILD_SHA)"

# 8. Restore valid edit -> ws sync --rebuild succeeds, clean status, ws lock + ws lock --check pass
cp "$C3A_CLI_ROOT/demo_ws.valid.telos" "$C3A_CLI_DIR/modules/demo_ws.telos"
C3A_SYNC_JSON="$("$OUT_DIR/telos_stage2" ws sync --dir "$C3A_CLI_DIR" --rebuild)"
echo "C3A ws sync --rebuild: $C3A_SYNC_JSON"
c3a_assert_json "ws sync --rebuild" "$C3A_SYNC_JSON" \
    "d['ok'] is True and d['rebuilt'] is True and d['proof_cache_hits'] == 0 and d['proof_cache_misses'] == 3"
C3A_ST4_JSON="$("$OUT_DIR/telos_stage2" ws status --dir "$C3A_CLI_DIR")"
echo "C3A ws status (post rebuild): $C3A_ST4_JSON"
c3a_assert_json "ws status post-rebuild" "$C3A_ST4_JSON" \
    "d['ok'] is True and d['dirty_modules'] == 0 and d['modules'][0]['status'] == 'clean'"
"$OUT_DIR/telos_stage2" ws lock --dir "$C3A_CLI_DIR" >/dev/null
C3A_LKC3_JSON="$("$OUT_DIR/telos_stage2" ws lock --dir "$C3A_CLI_DIR" --check)"
echo "C3A ws lock --check (post rebuild): $C3A_LKC3_JSON"
c3a_assert_json "ws lock --check post-rebuild" "$C3A_LKC3_JSON" "d['ok'] is True and d['in_sync'] is True"

echo "SELF-HOST FIXED POINT VERIFIED: Stage-2 == Stage-3 (IR + ELF .o bit-for-bit identical)"
