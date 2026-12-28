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

echo "=== [3/6] Stage-1 (Telos) -> Stage-2 (Telos) [self-verifying all 22 modules + LLVM 18 emit] ==="
LD_LIBRARY_PATH="/usr/lib/llvm-18/lib:${LD_LIBRARY_PATH:-}" \
    "$OUT_DIR/telos_stage1" ws build --dir "$SELF_DIR" -O2 \
    --emit-ir  "$OUT_DIR/stage2.ll" \
    --emit-obj "$OUT_DIR/stage2.o" \
    --emit-exe "$OUT_DIR/telos_stage2" \
    --link-obj "$OUT_DIR/telos_host_shim.o" \
    -L/usr/lib/llvm-18/lib -lLLVM-18 -lz3

echo "=== [4/6] Stage-2 (Telos) -> Stage-3 (Telos) [standalone, zero LD_LIBRARY_PATH] ==="
"$OUT_DIR/telos_stage2" ws build --dir "$SELF_DIR" -O2 \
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

echo "SELF-HOST FIXED POINT VERIFIED: Stage-2 == Stage-3 (IR + ELF .o bit-for-bit identical)"
