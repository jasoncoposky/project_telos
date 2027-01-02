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

echo "=== [1/6] Verifying zero C host shim (100% pure-Telos FFI) ==="
if [ -e "$SELF_DIR/shim/telos_host_shim.c" ]; then
    echo "FAIL: legacy C host shim still exists at $SELF_DIR/shim/telos_host_shim.c" >&2
    exit 1
fi
rm -f "$OUT_DIR/telos_host_shim.o"

LLVM_LIB_DIR="${TELOS_LLVM_LIB_DIR:-/usr/lib/llvm-18/lib}"
Z3_LINK_ARGS=()
if [ -n "${TELOS_Z3_LIB_DIR:-}" ]; then
    Z3_LINK_ARGS+=("-L${TELOS_Z3_LIB_DIR}")
fi

echo "=== [2/6] Stage-0 -> Stage-1 (Telos) ==="
"$TELOS_STAGE0" ws build --dir "$SELF_DIR" -O2 \
    --emit-exe "$OUT_DIR/telos_stage1" \
    "-L${LLVM_LIB_DIR}" "${Z3_LINK_ARGS[@]}" -lLLVM-18 -lz3

echo "=== [3/6] Stage-1 (Telos) -> Stage-2 (Telos) [self-verifying all workspace modules + LLVM 18 emit] ==="
LD_LIBRARY_PATH="${LLVM_LIB_DIR}${LD_LIBRARY_PATH:+:${LD_LIBRARY_PATH}}" \
    "$OUT_DIR/telos_stage1" ws build --no-cache --dir "$SELF_DIR" -O2 \
    --emit-ir  "$OUT_DIR/stage2.ll" \
    --emit-obj "$OUT_DIR/stage2.o" \
    --emit-exe "$OUT_DIR/telos_stage2" \
    "-L${LLVM_LIB_DIR}" "${Z3_LINK_ARGS[@]}" -lLLVM-18 -lz3

echo "=== [4/6] Stage-2 (Telos) -> Stage-3 (Telos) [standalone, zero LD_LIBRARY_PATH] ==="
env -u LD_LIBRARY_PATH "$OUT_DIR/telos_stage2" ws build --no-cache --dir "$SELF_DIR" -O2 \
    --emit-ir  "$OUT_DIR/stage3.ll" \
    --emit-obj "$OUT_DIR/stage3.o" \
    --emit-exe "$OUT_DIR/telos_stage3" \
    "-L${LLVM_LIB_DIR}" "${Z3_LINK_ARGS[@]}" -lLLVM-18 -lz3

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
    (body
      (if (and (gte (var x) (i64 0)) (lte (var x) (i64 1000)))
        (then (ret (add (var x) (i64 10))))
        (else (ret (i64 0))))))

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

echo "=== [C3B-1/4] Pure-Telos RFC 8259 JSON Engine (telos_sh_json) & Extra-Field Manifest Parsing ==="
C3B_JSON_WS="$OUT_DIR/c3b_json"
rm -rf "$C3B_JSON_WS"
mkdir -p "$C3B_JSON_WS/modules"
cp "$SELF_DIR/modules/telos_sh_buf.telos" "$C3B_JSON_WS/modules/"
cp "$SELF_DIR/modules/telos_sh_json.telos" "$C3B_JSON_WS/modules/"

cat > "$C3B_JSON_WS/telos.workspace.json" <<'EOF'
{
  "schema_version": 1,
  "workspace_name": "c3b_json",
  "default_format": "sexpr",
  "modules": [
    { "name": "telos_sh_buf", "path": "modules/telos_sh_buf.telos" },
    { "name": "telos_sh_json", "path": "modules/telos_sh_json.telos" },
    { "name": "c3b_json_test", "path": "modules/c3b_json_test.telos" }
  ]
}
EOF

cat > "$C3B_JSON_WS/modules/c3b_json_test.telos" <<'EOF'
(module "c3b_json_test"
  (ir_version 10)
  (import "telos_sh_buf" (as "buf"))
  (import "telos_sh_json" (as "json"))

  (fn "fn:make_nested_arr" (name "make_nested_arr") (export_c false) (vis private)
    (params (depth i64) (out (mut_ref (vec u8))))
    (ret void)
    (effects read_mem write_mem alloc)
    (requires (gte (var depth) (i64 0)) (lte (var depth) (i64 256)))
    (body
      (let i i64 (i64 0))
      (while (lt (var i) (var depth))
        (invariant (gte (var i) (i64 0)) (lte (var i) (var depth)))
        (decreases (sub (var depth) (var i)))
        (body
          (expr (vec_push (var out) (cast u8 (i32 91))))
          (set i (add (var i) (i64 1)))))
      (expr (vec_push (var out) (cast u8 (i32 48))))
      (set i (i64 0))
      (while (lt (var i) (var depth))
        (invariant (gte (var i) (i64 0)) (lte (var i) (var depth)))
        (decreases (sub (var depth) (var i)))
        (body
          (expr (vec_push (var out) (cast u8 (i32 93))))
          (set i (add (var i) (i64 1)))))
      (ret)))

  (fn "fn:test_json_types" (name "test_json_types") (export_c false) (vis public)
    (params) (ret i64) (effects read_mem write_mem alloc)
    (body
      (let doc (struct "json::JsonDoc") (call "json::fn:json_doc_new"))
      (let src (slice u8) (strz_as_slice (str_z "{\"n\":null,\"t\":true,\"f\":false,\"i\":-42,\"big\":9223372036854775807,\"fl\":3.14e-2,\"s\":\"hi\",\"a\":[10,20],\"o\":{\"k\":9}}")))
      (let root i32 (call "json::fn:json_parse" (var src) (borrow_mut doc)))
      (if (lt (var root) (i32 0)) (then (ret (i64 10))))
      (if (neq (call "json::fn:json_node_kind" (borrow doc) (var root)) (call "json::fn:jk_obj")) (then (ret (i64 11))))
      (let n_id i32 (call "json::fn:json_obj_get" (borrow doc) (var root) (strz_as_slice (str_z "n"))))
      (if (neq (call "json::fn:json_node_kind" (borrow doc) (var n_id)) (call "json::fn:jk_null")) (then (ret (i64 12))))
      (let t_id i32 (call "json::fn:json_obj_get" (borrow doc) (var root) (strz_as_slice (str_z "t"))))
      (let f_id i32 (call "json::fn:json_obj_get" (borrow doc) (var root) (strz_as_slice (str_z "f"))))
      (let bv i32 (i32 -1))
      (if (or (eq (call "json::fn:json_get_bool" (borrow doc) (var t_id) (borrow_mut bv)) (i32 0)) (neq (var bv) (i32 1))) (then (ret (i64 13))))
      (if (or (eq (call "json::fn:json_get_bool" (borrow doc) (var f_id) (borrow_mut bv)) (i32 0)) (neq (var bv) (i32 0))) (then (ret (i64 14))))
      (let i_id i32 (call "json::fn:json_obj_get" (borrow doc) (var root) (strz_as_slice (str_z "i"))))
      (let big_id i32 (call "json::fn:json_obj_get" (borrow doc) (var root) (strz_as_slice (str_z "big"))))
      (let iv i64 (i64 0))
      (if (or (eq (call "json::fn:json_get_i64" (borrow doc) (var i_id) (borrow_mut iv)) (i32 0)) (neq (var iv) (i64 -42))) (then (ret (i64 15))))
      (if (or (eq (call "json::fn:json_get_i64" (borrow doc) (var big_id) (borrow_mut iv)) (i32 0)) (neq (var iv) (i64 9223372036854775807))) (then (ret (i64 16))))
      (let fl_id i32 (call "json::fn:json_obj_get" (borrow doc) (var root) (strz_as_slice (str_z "fl"))))
      (if (neq (call "json::fn:json_node_kind" (borrow doc) (var fl_id)) (call "json::fn:jk_float")) (then (ret (i64 17))))
      (let fl_s (vec u8) (vec_new u8))
      (if (eq (call "json::fn:json_copy_str" (borrow doc) (var fl_id) (borrow_mut fl_s)) (i32 0)) (then (ret (i64 18))))
      (if (not (slice_eq (vec_as_slice (var fl_s)) (strz_as_slice (str_z "3.14e-2")))) (then (ret (i64 19))))
      (let s_id i32 (call "json::fn:json_obj_get" (borrow doc) (var root) (strz_as_slice (str_z "s"))))
      (if (not (call "json::fn:json_str_eq" (borrow doc) (var s_id) (strz_as_slice (str_z "hi")))) (then (ret (i64 20))))
      (let a_id i32 (call "json::fn:json_obj_get" (borrow doc) (var root) (strz_as_slice (str_z "a"))))
      (if (neq (call "json::fn:json_arr_len" (borrow doc) (var a_id)) (i64 2)) (then (ret (i64 21))))
      (let a1 i32 (call "json::fn:json_arr_get" (borrow doc) (var a_id) (i64 1)))
      (if (or (eq (call "json::fn:json_get_i64" (borrow doc) (var a1) (borrow_mut iv)) (i32 0)) (neq (var iv) (i64 20))) (then (ret (i64 22))))
      (let o_id i32 (call "json::fn:json_obj_get" (borrow doc) (var root) (strz_as_slice (str_z "o"))))
      (let k_id i32 (call "json::fn:json_obj_get" (borrow doc) (var o_id) (strz_as_slice (str_z "k"))))
      (if (or (eq (call "json::fn:json_get_i64" (borrow doc) (var k_id) (borrow_mut iv)) (i32 0)) (neq (var iv) (i64 9))) (then (ret (i64 23))))
      (ret (i64 1))))

  (fn "fn:test_json_escapes" (name "test_json_escapes") (export_c false) (vis public)
    (params) (ret i64) (effects read_mem write_mem alloc)
    (body
      (let doc (struct "json::JsonDoc") (call "json::fn:json_doc_new"))
      (let src (slice u8) (strz_as_slice (str_z "\"a\\\"b\\\\c\\nd\\te\\u0041\\uD83D\\uDE00\"")))
      (let root i32 (call "json::fn:json_parse" (var src) (borrow_mut doc)))
      (if (lt (var root) (i32 0)) (then (ret (i64 10))))
      (let out (vec u8) (vec_new u8))
      (if (eq (call "json::fn:json_copy_str" (borrow doc) (var root) (borrow_mut out)) (i32 0)) (then (ret (i64 11))))
      ;; Expected bytes: a " b \ c \n d \t e A F0 9F 98 80 (14 bytes)
      (let sl (slice u8) (vec_as_slice (var out)))
      (if (neq (slice_len (var sl)) (i64 14)) (then (ret (i64 12))))
      (if (neq (cast i32 (slice_index (var sl) (i64 0))) (i32 97)) (then (ret (i64 13))))
      (if (neq (cast i32 (slice_index (var sl) (i64 1))) (i32 34)) (then (ret (i64 14))))
      (if (neq (cast i32 (slice_index (var sl) (i64 3))) (i32 92)) (then (ret (i64 15))))
      (if (neq (cast i32 (slice_index (var sl) (i64 5))) (i32 10)) (then (ret (i64 16))))
      (if (neq (cast i32 (slice_index (var sl) (i64 7))) (i32 9)) (then (ret (i64 17))))
      (if (neq (cast i32 (slice_index (var sl) (i64 9))) (i32 65)) (then (ret (i64 18))))
      (if (neq (cast i32 (slice_index (var sl) (i64 10))) (i32 240)) (then (ret (i64 19))))
      (if (neq (cast i32 (slice_index (var sl) (i64 11))) (i32 159)) (then (ret (i64 20))))
      (if (neq (cast i32 (slice_index (var sl) (i64 12))) (i32 152)) (then (ret (i64 21))))
      (if (neq (cast i32 (slice_index (var sl) (i64 13))) (i32 128)) (then (ret (i64 22))))
      (ret (i64 1))))

  (fn "fn:test_json_rejections" (name "test_json_rejections") (export_c false) (vis public)
    (params) (ret i64) (effects read_mem write_mem alloc)
    (body
      (let d1 (struct "json::JsonDoc") (call "json::fn:json_doc_new"))
      (if (gte (call "json::fn:json_parse" (strz_as_slice (str_z "01")) (borrow_mut d1)) (i32 0)) (then (ret (i64 10))))
      (let d2 (struct "json::JsonDoc") (call "json::fn:json_doc_new"))
      (if (gte (call "json::fn:json_parse" (strz_as_slice (str_z "{\"a\":1} junk")) (borrow_mut d2)) (i32 0)) (then (ret (i64 11))))
      (let d3 (struct "json::JsonDoc") (call "json::fn:json_doc_new"))
      (if (gte (call "json::fn:json_parse" (strz_as_slice (str_z "\"\\uD800\"")) (borrow_mut d3)) (i32 0)) (then (ret (i64 12))))
      (let d4 (struct "json::JsonDoc") (call "json::fn:json_doc_new"))
      (if (gte (call "json::fn:json_parse" (strz_as_slice (str_z "\"\\uDC00\"")) (borrow_mut d4)) (i32 0)) (then (ret (i64 13))))
      (let ctl (vec u8) (vec_new u8))
      (expr (vec_push (var ctl) (cast u8 (i32 34))))
      (expr (vec_push (var ctl) (cast u8 (i32 10))))
      (expr (vec_push (var ctl) (cast u8 (i32 34))))
      (let d5 (struct "json::JsonDoc") (call "json::fn:json_doc_new"))
      (if (gte (call "json::fn:json_parse" (vec_as_slice (var ctl)) (borrow_mut d5)) (i32 0)) (then (ret (i64 14))))
      (ret (i64 1))))

  (fn "fn:test_json_depth" (name "test_json_depth") (export_c false) (vis public)
    (params) (ret i64) (effects read_mem write_mem alloc)
    (body
      (let s64 (vec u8) (vec_new u8))
      (expr (call "fn:make_nested_arr" (i64 64) (borrow_mut s64)))
      (let d64 (struct "json::JsonDoc") (call "json::fn:json_doc_new"))
      (if (lt (call "json::fn:json_parse" (vec_as_slice (var s64)) (borrow_mut d64)) (i32 0)) (then (ret (i64 10))))
      (let s65 (vec u8) (vec_new u8))
      (expr (call "fn:make_nested_arr" (i64 65) (borrow_mut s65)))
      (let d65a (struct "json::JsonDoc") (call "json::fn:json_doc_new"))
      (if (gte (call "json::fn:json_parse" (vec_as_slice (var s65)) (borrow_mut d65a)) (i32 0)) (then (ret (i64 11))))
      (let d65b (struct "json::JsonDoc") (call "json::fn:json_doc_new"))
      (if (lt (call "json::fn:json_parse_with_depth" (vec_as_slice (var s65)) (borrow_mut d65b) (i64 128)) (i32 0)) (then (ret (i64 12))))
      (ret (i64 1))))

  (fn "fn:test_json_dup_key" (name "test_json_dup_key") (export_c false) (vis public)
    (params) (ret i64) (effects read_mem write_mem alloc)
    (body
      (let doc (struct "json::JsonDoc") (call "json::fn:json_doc_new"))
      (let root i32 (call "json::fn:json_parse" (strz_as_slice (str_z "{\"k\":1,\"k\":2,\"k\":3}")) (borrow_mut doc)))
      (if (lt (var root) (i32 0)) (then (ret (i64 10))))
      (let kid i32 (call "json::fn:json_obj_get" (borrow doc) (var root) (strz_as_slice (str_z "k"))))
      (let iv i64 (i64 0))
      (if (or (eq (call "json::fn:json_get_i64" (borrow doc) (var kid) (borrow_mut iv)) (i32 0)) (neq (var iv) (i64 3))) (then (ret (i64 11))))
      (ret (i64 1))))

  (fn "fn:test_json_writer_rt" (name "test_json_writer_rt") (export_c false) (vis public)
    (params) (ret i64) (effects read_mem write_mem alloc)
    (body
      (let raw (vec u8) (vec_new u8))
      (expr (vec_push (var raw) (cast u8 (i32 34))))
      (expr (vec_push (var raw) (cast u8 (i32 92))))
      (expr (vec_push (var raw) (cast u8 (i32 10))))
      (expr (vec_push (var raw) (cast u8 (i32 9))))
      (expr (vec_push (var raw) (cast u8 (i32 1))))
      (let buf (vec u8) (vec_new u8))
      (expr (vec_extend_slice (var buf) (strz_as_slice (str_z "{\"s\":"))))
      (expr (call "json::fn:json_push_str" (borrow_mut buf) (vec_as_slice (var raw))))
      (expr (vec_extend_slice (var buf) (strz_as_slice (str_z ",\"n\":"))))
      (expr (call "json::fn:json_push_i64" (borrow_mut buf) (i64 -98765)))
      (expr (vec_extend_slice (var buf) (strz_as_slice (str_z ",\"u\":"))))
      (expr (call "json::fn:json_push_u64" (borrow_mut buf) (u64 123456)))
      (expr (vec_extend_slice (var buf) (strz_as_slice (str_z ",\"b\":"))))
      (expr (call "json::fn:json_push_bool" (borrow_mut buf) (bool true)))
      (expr (vec_push (var buf) (cast u8 (i32 125))))
      (let doc (struct "json::JsonDoc") (call "json::fn:json_doc_new"))
      (let root i32 (call "json::fn:json_parse" (vec_as_slice (var buf)) (borrow_mut doc)))
      (if (lt (var root) (i32 0)) (then (ret (i64 10))))
      (let sid i32 (call "json::fn:json_obj_get" (borrow doc) (var root) (strz_as_slice (str_z "s"))))
      (let decoded (vec u8) (vec_new u8))
      (if (eq (call "json::fn:json_copy_str" (borrow doc) (var sid) (borrow_mut decoded)) (i32 0)) (then (ret (i64 11))))
      (if (not (slice_eq (vec_as_slice (var decoded)) (vec_as_slice (var raw)))) (then (ret (i64 12))))
      (let nid i32 (call "json::fn:json_obj_get" (borrow doc) (var root) (strz_as_slice (str_z "n"))))
      (let iv i64 (i64 0))
      (if (or (eq (call "json::fn:json_get_i64" (borrow doc) (var nid) (borrow_mut iv)) (i32 0)) (neq (var iv) (i64 -98765))) (then (ret (i64 13))))
      (let uid i32 (call "json::fn:json_obj_get" (borrow doc) (var root) (strz_as_slice (str_z "u"))))
      (if (or (eq (call "json::fn:json_get_i64" (borrow doc) (var uid) (borrow_mut iv)) (i32 0)) (neq (var iv) (i64 123456))) (then (ret (i64 14))))
      (let bid i32 (call "json::fn:json_obj_get" (borrow doc) (var root) (strz_as_slice (str_z "b"))))
      (let bv i32 (i32 0))
      (if (or (eq (call "json::fn:json_get_bool" (borrow doc) (var bid) (borrow_mut bv)) (i32 0)) (neq (var bv) (i32 1))) (then (ret (i64 15))))
      (ret (i64 1))))

  (fn "fn:test_json_manifest_rollback" (name "test_json_manifest_rollback") (export_c false) (vis public)
    (params) (ret i64) (effects read_mem write_mem alloc)
    (body
      (let ws_name (vec u8) (vec_new u8))
      (expr (vec_extend_slice (var ws_name) (strz_as_slice (str_z "orig"))))
      (let pool (vec u8) (vec_new u8))
      (let mnames (vec (struct "buf::StrSpan")) (vec_new (struct "buf::StrSpan")))
      (let mpaths (vec (struct "buf::StrSpan")) (vec_new (struct "buf::StrSpan")))
      (let sp0 (struct "buf::StrSpan") (call "buf::fn:pool_intern" (borrow_mut pool) (strz_as_slice (str_z "seed"))))
      (expr (vec_push (var mnames) (var sp0)))
      (expr (vec_push (var mpaths) (var sp0)))
      (let bad_m (slice u8) (strz_as_slice (str_z "{\"workspace_name\":\"partial\",\"modules\":[{\"name\":\"ok\",\"path\":\"a.telos\"},{\"name\":\"bad\",\"path\":123}]}")))
      (let rc i32 (call "json::fn:json_parse_manifest" (var bad_m) (borrow_mut ws_name) (borrow_mut pool) (borrow_mut mnames) (borrow_mut mpaths)))
      (if (gte (var rc) (i32 0)) (then (ret (i64 10))))
      (if (not (slice_eq (vec_as_slice (var ws_name)) (strz_as_slice (str_z "orig")))) (then (ret (i64 11))))
      (if (neq (vec_len (var pool)) (i64 4)) (then (ret (i64 12))))
      (if (neq (vec_len (var mnames)) (i64 1)) (then (ret (i64 13))))
      (if (neq (vec_len (var mpaths)) (i64 1)) (then (ret (i64 14))))
      (ret (i64 1))))

  (test "c3b_json_types"             (target "fn:test_json_types")             (args) (expect (i64 1)))
  (test "c3b_json_escapes"           (target "fn:test_json_escapes")           (args) (expect (i64 1)))
  (test "c3b_json_rejections"        (target "fn:test_json_rejections")        (args) (expect (i64 1)))
  (test "c3b_json_depth"             (target "fn:test_json_depth")             (args) (expect (i64 1)))
  (test "c3b_json_dup_key"           (target "fn:test_json_dup_key")           (args) (expect (i64 1)))
  (test "c3b_json_writer_rt"         (target "fn:test_json_writer_rt")         (args) (expect (i64 1)))
  (test "c3b_json_manifest_rollback" (target "fn:test_json_manifest_rollback") (args) (expect (i64 1)))
)
EOF

C3B_JSON_OUT="$("$OUT_DIR/telos_stage2" ws test --dir "$C3B_JSON_WS")"
printf '%s\n' "$C3B_JSON_OUT"
if [[ "$C3B_JSON_OUT" != *"ws test: 7/7 passed"* ]]; then
    echo "FAIL: expected 'ws test: 7/7 passed' in C3B JSON ws test output" >&2
    exit 1
fi

# Extra-field & reordered-key manifest test
C3B_MWS="$OUT_DIR/c3b_manifest_ws"
rm -rf "$C3B_MWS"
mkdir -p "$C3B_MWS/modules"
cat > "$C3B_MWS/telos.workspace.json" <<'EOF'
{
  "kind": "name",
  "modules": [
    { "kind": "name", "path": "modules/m1.telos", "name": "m1" },
    { "path": "modules/m2.telos", "extra": 42, "name": "m2" }
  ],
  "default_format": "sexpr",
  "workspace_name": "reordered_extra_ws",
  "schema_version": 1
}
EOF
cat > "$C3B_MWS/modules/m1.telos" <<'EOF'
(module "m1" (ir_version 10)
  (fn "fn:one" (name "one") (export_c false) (vis public) (params) (ret i64) (effects) (body (ret (i64 1)))))
EOF
cat > "$C3B_MWS/modules/m2.telos" <<'EOF'
(module "m2" (ir_version 10)
  (fn "fn:two" (name "two") (export_c false) (vis public) (params) (ret i64) (effects) (body (ret (i64 2)))))
EOF
C3B_MWS_JSON="$("$OUT_DIR/telos_stage2" ws status --dir "$C3B_MWS")"
echo "C3B extra-field manifest ws status: $C3B_MWS_JSON"
c3a_assert_json "C3B extra-field manifest" "$C3B_MWS_JSON" \
    "d['ok'] is True and d['workspace_name'] == 'reordered_extra_ws' and d['module_count'] == 2"

echo "=== [C3B-2/4] Bidirectional telos fmt (S-expr <-> Stage-0 JSON IR), Stdin -, Float Normalization & Security Rejections ==="
C3B_FMT_DIR="$OUT_DIR/c3b_fmt"
rm -rf "$C3B_FMT_DIR"
mkdir -p "$C3B_FMT_DIR"

for FMT_MOD in telos_sh_buf telos_sh_codegen_expr; do
    ORIG="$SELF_DIR/modules/${FMT_MOD}.telos"
    S2_J1="$C3B_FMT_DIR/${FMT_MOD}_s2_1.json"
    S2_SX="$C3B_FMT_DIR/${FMT_MOD}_s2.telos"
    S2_J2="$C3B_FMT_DIR/${FMT_MOD}_s2_2.json"
    S0_SX="$C3B_FMT_DIR/${FMT_MOD}_s0_from_s2.telos"
    S0_J="$C3B_FMT_DIR/${FMT_MOD}_s0.json"
    S2_FROM_S0="$C3B_FMT_DIR/${FMT_MOD}_s2_from_s0.telos"

    "$OUT_DIR/telos_stage2" fmt --input "$ORIG" --to json > "$S2_J1"
    "$OUT_DIR/telos_stage2" fmt --input - --to sexpr < "$S2_J1" > "$S2_SX"
    "$OUT_DIR/telos_stage2" fmt --input - --to json < "$S2_SX" > "$S2_J2"

    if ! cmp -s "$S2_J1" "$S2_J2"; then
        echo "FAIL: telos fmt round-trip not byte-for-byte idempotent for $FMT_MOD" >&2
        exit 1
    fi
    "$TELOS_STAGE0" fmt --input "$S2_J1" --to sexpr > "$S0_SX"
    if [ ! -s "$S0_SX" ]; then
        echo "FAIL: Stage-0 fmt produced empty sexpr from Stage-2 JSON for $FMT_MOD" >&2
        exit 1
    fi
    "$TELOS_STAGE0" fmt --input "$ORIG" --to json > "$S0_J"
    "$OUT_DIR/telos_stage2" fmt --input - --to sexpr < "$S0_J" > "$S2_FROM_S0"
    if [ ! -s "$S2_FROM_S0" ]; then
        echo "FAIL: Stage-2 fmt produced empty sexpr from Stage-0 JSON for $FMT_MOD" >&2
        exit 1
    fi
    echo "OK: fmt round-trip idempotent + bidirectional Stage-0 interop verified for $FMT_MOD ($(stat -c %s "$S2_J1") B JSON)"
done

# Float normalization
cat > "$C3B_FMT_DIR/float_norm.telos" <<'EOF'
(module "float_norm"
  (ir_version 10)
  (fn "fn:floats" (name "floats") (export_c false) (vis public)
    (params) (ret f64) (effects)
    (body
      (let a f64 (f64 01.5))
      (let b f64 (f64 -00.5))
      (let c f64 (f64 +1.5))
      (let d f64 (f64 1.))
      (let e f64 (f64 1.e5))
      (ret (add (add (add (add (var a) (var b)) (var c)) (var d)) (var e)))))
)
EOF
"$OUT_DIR/telos_stage2" fmt --input "$C3B_FMT_DIR/float_norm.telos" --to json > "$C3B_FMT_DIR/float_norm.json"
python3 - "$C3B_FMT_DIR/float_norm.json" <<'PY'
import json, sys
d = json.loads(open(sys.argv[1]).read())
assert d["module_name"] == "float_norm" and d["ir_version"] == 10
body = d["functions"][0]["body"]
vals = [st["init"]["value"] for st in body[:5]]
assert all(st["init"]["kind"] == "lit_f64" for st in body[:5]), body[:5]
assert vals == [1.5, -0.5, 1.5, 1.0, 1e5], f"unexpected normalized floats: {vals!r}"
PY
"$TELOS_STAGE0" fmt --input "$C3B_FMT_DIR/float_norm.json" --to sexpr > "$C3B_FMT_DIR/float_norm_s0.telos"
echo "OK: S-expr float normalization emits valid RFC 8259 JSON ([1.5, -0.5, 1.5, 1.0, 1e5]) accepted by json.loads and Stage-0"

# Fail-closed fmt rejections (rc != 0, 0 bytes on stdout, exact stderr diagnostic)
c3b_expect_fmt_reject() {
    local label="$1"
    local expect_pat="$2"
    local stdin_file="$3"
    shift 3
    local out_f="$C3B_FMT_DIR/reject_stdout.tmp"
    local err_f="$C3B_FMT_DIR/reject_stderr.tmp"
    rm -f "$out_f" "$err_f"
    set +e
    if [ -n "$stdin_file" ]; then
        "$@" < "$stdin_file" > "$out_f" 2> "$err_f"
    else
        "$@" > "$out_f" 2> "$err_f"
    fi
    local rc=$?
    set -e
    local sz=0
    if [ -f "$out_f" ]; then
        sz="$(stat -c %s "$out_f")"
    fi
    local err_txt=""
    if [ -f "$err_f" ]; then
        err_txt="$(cat "$err_f")"
    fi
    if [ "$rc" -eq 0 ]; then
        echo "FAIL: fmt rejection '$label' unexpectedly succeeded!" >&2
        exit 1
    fi
    if [ "$sz" -ne 0 ]; then
        echo "FAIL: fmt rejection '$label' leaked $sz bytes to stdout!" >&2
        exit 1
    fi
    if [[ "$err_txt" != *"$expect_pat"* ]]; then
        echo "FAIL: fmt rejection '$label' stderr mismatch (expected '$expect_pat'): $err_txt" >&2
        exit 1
    fi
    echo "OK (fmt rejected rc=$rc, 0 stdout bytes, matched '$expect_pat'): $label"
}

cat > "$C3B_FMT_DIR/bad_f64_inj.json" <<'EOF'
{"ir_version":10,"module_name":"bad_f64","imports":[],"structs":[],"externs":[],"functions":[{"id":"fn:f","name":"f","visibility":"public","export_c":false,"params":[],"ret_type":"f64","effects":[],"requires":[],"ensures":[],"body":[{"kind":"return","value":{"kind":"lit_f64","value":"0.0) (call \"evil\""}}]}],"tests":[]}
EOF
cat > "$C3B_FMT_DIR/bad_ident_inj.json" <<'EOF'
{"ir_version":10,"module_name":"bad_ident","imports":[],"structs":[],"externs":[],"functions":[{"id":"fn:f","name":"f","visibility":"public","export_c":false,"params":[{"name":"x) (ret (i32 0","type":"i32"}],"ret_type":"i32","effects":[],"requires":[],"ensures":[],"body":[{"kind":"return","value":{"kind":"var","name":"x) (ret (i32 0"}}]}],"tests":[]}
EOF
cat > "$C3B_FMT_DIR/bad_align.json" <<'EOF'
{"ir_version":10,"module_name":"bad_align","imports":[],"structs":[{"name":"S","visibility":"public","align":3,"fields":[{"name":"x","type":"i64"}]}],"externs":[],"functions":[],"tests":[]}
EOF
cat > "$C3B_FMT_DIR/bad_enums.json" <<'EOF'
{"ir_version":10,"module_name":"bad_enums","imports":[],"structs":[],"enums":[{"name":"E","variants":["A"]}],"externs":[],"functions":[],"tests":[]}
EOF
printf '{not valid json' > "$C3B_FMT_DIR/bad_json.json"
printf '(module "bad_sexpr" (unclosed' > "$C3B_FMT_DIR/bad_sexpr.telos"
: > "$C3B_FMT_DIR/empty.in"

c3b_expect_fmt_reject "lit_f64 injection"      "invalid function declaration in JSON IR"            "" "$OUT_DIR/telos_stage2" fmt --input "$C3B_FMT_DIR/bad_f64_inj.json" --to sexpr
c3b_expect_fmt_reject "bare-ident injection"   "invalid function declaration in JSON IR"            "" "$OUT_DIR/telos_stage2" fmt --input "$C3B_FMT_DIR/bad_ident_inj.json" --to sexpr
c3b_expect_fmt_reject "non-pow2 align: 3"      "invalid struct declaration in JSON IR"              "" "$OUT_DIR/telos_stage2" fmt --input "$C3B_FMT_DIR/bad_align.json" --to sexpr
c3b_expect_fmt_reject "non-empty enums"        "unsupported non-empty enums in JSON IR"             "" "$OUT_DIR/telos_stage2" fmt --input "$C3B_FMT_DIR/bad_enums.json" --to sexpr
c3b_expect_fmt_reject "malformed JSON"         "invalid JSON IR module"                             "" "$OUT_DIR/telos_stage2" fmt --input "$C3B_FMT_DIR/bad_json.json" --to sexpr
c3b_expect_fmt_reject "malformed S-expr"       "unknown decl"                                       "" "$OUT_DIR/telos_stage2" fmt --input "$C3B_FMT_DIR/bad_sexpr.telos" --to json
c3b_expect_fmt_reject "empty stdin"            "empty input"                                        "$C3B_FMT_DIR/empty.in" "$OUT_DIR/telos_stage2" fmt --input - --to json
c3b_expect_fmt_reject "invalid --to yaml"      "invalid --to format"                                "" "$OUT_DIR/telos_stage2" fmt --input "$C3B_FMT_DIR/float_norm.telos" --to yaml
c3b_expect_fmt_reject "disallowed --emit-exe"  "flag is not valid for fmt"                          "" "$OUT_DIR/telos_stage2" fmt --input "$C3B_FMT_DIR/float_norm.telos" --to json --emit-exe "$C3B_FMT_DIR/nope"
c3b_expect_fmt_reject "disallowed --lto"       "flag is not valid for fmt"                          "" "$OUT_DIR/telos_stage2" fmt --input "$C3B_FMT_DIR/float_norm.telos" --to json --lto
c3b_expect_fmt_reject "duplicate --to"         "duplicate --to flag"                                "" "$OUT_DIR/telos_stage2" fmt --input "$C3B_FMT_DIR/float_norm.telos" --to json --to sexpr

echo "=== [C3B-3/4] Z3 Contract Explainer (explain / ws explain) & Enriched Prisma-Compatible ws verify JSON ==="
C3B_EXP_WS="$OUT_DIR/c3b_explain"
rm -rf "$C3B_EXP_WS"
mkdir -p "$C3B_EXP_WS/modules"

cat > "$C3B_EXP_WS/telos.workspace.json" <<'EOF'
{
  "schema_version": 1,
  "workspace_name": "c3b_explain",
  "default_format": "sexpr",
  "modules": [
    { "name": "exp_mod", "path": "modules/exp_mod.telos" }
  ]
}
EOF

cat > "$C3B_EXP_WS/modules/exp_mod.telos" <<'EOF'
(module "exp_mod"
  (ir_version 10)

  (fn "fn:helper_id" (name "helper_id") (export_c false) (vis private)
    (params (v i64)) (ret i64) (effects)
    (body (ret (var v))))

  (fn "fn:strong_add" (name "strong_add") (export_c true) (vis public)
    (params (a i64) (b i64)) (ret i64) (effects)
    (requires (gte (var a) (i64 0)) (lte (var a) (i64 100))
              (gte (var b) (i64 0)) (lte (var b) (i64 100)))
    (ensures (eq (var result) (add (var a) (var b))))
    (body (ret (add (var a) (var b)))))

  (fn "fn:partial_inc" (name "partial_inc") (export_c false) (vis public)
    (params (x i64)) (ret i64) (effects)
    (requires (gte (var x) (i64 0)) (lte (var x) (i64 100)))
    (ensures (gt (var result) (var x)))
    (body (ret (add (var x) (i64 1)))))

  (fn "fn:unconstrained_fn" (name "unconstrained_fn") (export_c false) (vis public)
    (params (x i64)) (ret i64) (effects)
    (body (ret (var x))))

  (fn "fn:vacuous_fn" (name "vacuous_fn") (export_c false) (vis public)
    (params (x i64)) (ret i64) (effects)
    (requires (gt (var x) (i64 10)) (lt (var x) (i64 5)))
    (ensures (eq (var result) (var x)))
    (body (ret (var x))))

  (fn "fn:tautological_fn" (name "tautological_fn") (export_c false) (vis public)
    (params (x i64)) (ret i64) (effects)
    (ensures (eq (var result) (var result)))
    (body (ret (var x))))

  (fn "fn:void_mut_ref" (name "void_mut_ref") (export_c false) (vis public)
    (params (p (mut_ref i64))) (ret void) (effects read_mem write_mem)
    (requires (gte (deref (var p)) (i64 0)) (lte (deref (var p)) (i64 100)))
    (ensures (gte (deref (var p)) (i64 0)))
    (body
      (deref_set p (add (deref (var p)) (i64 1)))
      (ret)))

  (fn "fn:pos_only" (name "pos_only") (export_c false) (vis public)
    (params (x i64)) (ret i64) (effects)
    (requires (gt (var x) (i64 0)) (lte (var x) (i64 100)))
    (ensures (gt (var result) (i64 0)))
    (body (ret (var x))))

  (fn "fn:nonneg_zero" (name "nonneg_zero") (export_c false) (vis public)
    (params (x i64)) (ret i64) (effects)
    (requires (gte (var x) (i64 0)) (lte (var x) (i64 100)))
    (ensures (gte (var result) (i64 0)))
    (body (ret (var x))))

  (fn "fn:no_false_range" (name "no_false_range") (export_c false) (vis public)
    (params (x i64) (y i64)) (ret i64) (effects)
    (requires (and (gte (call "fn:helper_id" (var x)) (i64 0))
                   (lte (call "fn:helper_id" (var y)) (i64 10))))
    (ensures (gte (var result) (i64 0)))
    (body (ret (i64 1))))
)
EOF

C3B_EXP_WS_JSON="$("$OUT_DIR/telos_stage2" ws explain --dir "$C3B_EXP_WS" --json)"
C3B_EXP_WS_MD="$("$OUT_DIR/telos_stage2" ws explain --dir "$C3B_EXP_WS" --markdown)"
C3B_EXP_MOD_JSON="$("$OUT_DIR/telos_stage2" explain --input "$C3B_EXP_WS/modules/exp_mod.telos" --json)"

python3 - "$C3B_EXP_WS_JSON" "$C3B_EXP_WS_MD" "$C3B_EXP_MOD_JSON" <<'PY'
import json, sys

ws_rep = json.loads(sys.argv[1])
ws_md = sys.argv[2]
mod_rep = json.loads(sys.argv[3])

for label, rep in [("ws explain", ws_rep), ("explain --input", mod_rep)]:
    assert set(rep.keys()) == {"ok", "workspace_or_module", "error", "functions"}, f"{label}: bad top keys {rep.keys()}"
    assert rep["ok"] is True and rep["error"] == "", f"{label}: {rep}"
    assert len(rep["functions"]) == 9, f"{label}: expected 9 public fns, got {len(rep['functions'])}"

req_fn_keys = {
    "module_name", "tier", "protocol", "fn_id", "fn_name", "signature_display", "is_public", "export_c",
    "strength", "strength_reason", "requires_english", "requires_sexpr",
    "ensures_english", "ensures_sexpr", "allowed_effects", "forbidden_effects",
    "loop_summaries", "security_notes", "valid_examples", "rejected_examples",
    "mutations_audited", "total_mutants", "killed_by_contract", "killed_by_test",
    "ambiguity_questions",
    "tcb_direct_count", "tcb_transitive_count", "tcb_uncontracted_count", "tcb_assumptions",
}
by_name = {fn["fn_name"]: fn for fn in ws_rep["functions"]}
for name, fn in by_name.items():
    assert set(fn.keys()) == req_fn_keys, f"{name}: keys mismatch {set(fn.keys()) ^ req_fn_keys}"
    assert fn["mutations_audited"] is False
    assert fn["ambiguity_questions"] == []

# All 5 strength grades + void mut_ref
assert by_name["strong_add"]["strength"] == "strong"
assert by_name["partial_inc"]["strength"] == "partial"
assert by_name["unconstrained_fn"]["strength"] == "unconstrained"
assert by_name["vacuous_fn"]["strength"] == "vacuous"
assert by_name["tautological_fn"]["strength"] == "tautological"
assert by_name["void_mut_ref"]["strength"] == "partial"

# Concrete distinct Z3 valid & rejected witnesses
sa = by_name["strong_add"]
assert len(sa["valid_examples"]) >= 2, f"expected >=2 valid witnesses: {sa['valid_examples']}"
seen_args = {tuple((a["name"], a["value"]) for a in ex["args"]) for ex in sa["valid_examples"]}
assert len(seen_args) == len(sa["valid_examples"]), f"duplicate valid witnesses: {sa['valid_examples']}"
assert len(sa["rejected_examples"]) >= 1, f"expected rejected examples: {sa['rejected_examples']}"
for rex in sa["rejected_examples"]:
    assert rex["kind"] == "near_miss_rejected"
    assert rex["violated_clause"] != ""

# Vacuous fn has 0 valid examples
assert len(by_name["vacuous_fn"]["valid_examples"]) == 0

# pos_only has ZERO false zero_boundary labels (with >=2 witnesses including diverse); nonneg_zero HAS zero_boundary
pos_kinds = [ex["kind"] for ex in by_name["pos_only"]["valid_examples"]]
nn_kinds = [ex["kind"] for ex in by_name["nonneg_zero"]["valid_examples"]]
assert len(pos_kinds) >= 2 and "diverse" in pos_kinds, f"expected >=2 witnesses with diverse on pos_only: {by_name['pos_only']['valid_examples']}"
assert "zero_boundary" not in pos_kinds, f"false zero_boundary on pos_only: {by_name['pos_only']['valid_examples']}"
assert "zero_boundary" in nn_kinds, f"missing zero_boundary on nonneg_zero: {by_name['nonneg_zero']['valid_examples']}"

# no_false_range keeps both calls (not falsely folded into a single chained range)
nfr_eng = by_name["no_false_range"]["requires_english"][0]
assert "x" in nfr_eng and "y" in nfr_eng and "and" in nfr_eng, f"unexpected no_false_range rendering: {nfr_eng!r}"

# Markdown output sanity
assert "# Contract Explanation:" in ws_md and "STRONG" in ws_md and "VACUOUS" in ws_md
print("OK: ws explain (--json/--markdown) & explain --input verified (5/5 strength grades + Z3 witnesses + edge cases)")
PY

# Fail-closed explain CLI rejections (with exact diagnostic assertions)
expect_reject_diag "explain --json --markdown conflict" "cannot specify both --json and --markdown"      "$OUT_DIR/telos_stage2" ws explain --dir "$C3B_EXP_WS" --json --markdown
expect_reject_diag "ws verify --with-mutations rejected" "flag is only valid for explain"                "$OUT_DIR/telos_stage2" ws verify --dir "$C3B_EXP_WS" --with-mutations
expect_reject_diag "explain unknown --module rejected"  "Module 'no_such_mod' not found in workspace"    "$OUT_DIR/telos_stage2" ws explain --dir "$C3B_EXP_WS" --module no_such_mod --json

# Enriched Prisma-compatible ws verify JSON (passing + failing VC)
C3B_VERIFY_OK_WS="$OUT_DIR/c3b_verify_ok"
rm -rf "$C3B_VERIFY_OK_WS"
mkdir -p "$C3B_VERIFY_OK_WS/modules"
cat > "$C3B_VERIFY_OK_WS/telos.workspace.json" <<'EOF'
{
  "schema_version": 1,
  "workspace_name": "c3b_verify_ok",
  "default_format": "sexpr",
  "modules": [
    { "name": "v_ok", "path": "modules/v_ok.telos" }
  ]
}
EOF
cat > "$C3B_VERIFY_OK_WS/modules/v_ok.telos" <<'EOF'
(module "v_ok" (ir_version 10)
  (fn "fn:inc" (name "inc") (export_c false) (vis public)
    (params (x i64)) (ret i64) (effects)
    (requires (gte (var x) (i64 0)) (lte (var x) (i64 100)))
    (ensures (gt (var result) (var x)))
    (body (ret (add (var x) (i64 1))))))
EOF
C3B_V_OK1="$("$OUT_DIR/telos_stage2" ws verify --dir "$C3B_VERIFY_OK_WS")"
C3B_V_OK2="$("$OUT_DIR/telos_stage2" ws verify --dir "$C3B_VERIFY_OK_WS")"
python3 - "$C3B_V_OK1" "$C3B_V_OK2" <<'PY'
import json, sys
d1, d2 = json.loads(sys.argv[1]), json.loads(sys.argv[2])
for d in (d1, d2):
    assert d["ok"] is True
    assert d["ordered_module_names"] == ["v_ok"]
    assert d["report"]["vc_checks_passed"] >= 1 and d["report"]["vc_checks_failed"] == 0
    assert d["module_reports"] == {"v_ok": {"ok": True, "tier": "verified_safe", "protocol": ""}}
    assert d["diagnostics"] == []
    assert "vc_checks_passed" in d and "proof_cache_hits" in d
assert d2["proof_cache_hits"] >= 1
print("OK: enriched ws verify PASS JSON schema verified")
PY

C3B_VERIFY_BAD_WS="$OUT_DIR/c3b_verify_bad"
rm -rf "$C3B_VERIFY_BAD_WS"
mkdir -p "$C3B_VERIFY_BAD_WS/modules"
cat > "$C3B_VERIFY_BAD_WS/telos.workspace.json" <<'EOF'
{
  "schema_version": 1,
  "workspace_name": "c3b_verify_bad",
  "default_format": "sexpr",
  "modules": [
    { "name": "v_bad", "path": "modules/v_bad.telos" }
  ]
}
EOF
cat > "$C3B_VERIFY_BAD_WS/modules/v_bad.telos" <<'EOF'
(module "v_bad" (ir_version 10)
  (fn "fn:bad_div" (name "bad_div") (export_c false) (vis public)
    (params (a i64) (b i64)) (ret i64) (effects)
    (body (ret (div (var a) (var b))))))
EOF
set +e
"$OUT_DIR/telos_stage2" ws verify --dir "$C3B_VERIFY_BAD_WS" > "$C3B_VERIFY_BAD_WS/stdout.json" 2> "$C3B_VERIFY_BAD_WS/stderr.txt"
C3B_VBAD_RC=$?
set -e
if [ "$C3B_VBAD_RC" -ne 2 ]; then
    echo "FAIL: failing VC ws verify expected rc=2, got rc=$C3B_VBAD_RC" >&2
    exit 1
fi
python3 - "$C3B_VERIFY_BAD_WS/stdout.json" "$C3B_VERIFY_BAD_WS/stderr.txt" <<'PY'
import json, sys
out = open(sys.argv[1]).read()
err = open(sys.argv[2]).read()
d = json.loads(out)
assert d["ok"] is False, d
assert d["report"]["vc_checks_failed"] >= 1, d
assert len(d["diagnostics"]) >= 1 and d["diagnostics"][0]["stage"] == "vc" and d["diagnostics"][0]["code"] == "div_by_zero", d
assert "[vc=div_by_zero]" in err, f"missing [vc=div_by_zero] on stderr: {err!r}"
print("OK: enriched ws verify FAIL JSON (stdout, rc=2, div_by_zero) + [vc=div_by_zero] diagnostic (stderr) verified")
PY

echo "=== [C3B-4/4] Core 11-Tool Pure-Telos JSON-RPC 2.0 Stdio MCP Server (mcp --stdio & --stdio) ==="
C3B_MCP_DIR="$OUT_DIR/c3b_mcp"
rm -rf "$C3B_MCP_DIR"
mkdir -p "$C3B_MCP_DIR/ws/modules"

cat > "$C3B_MCP_DIR/ws/telos.workspace.json" <<'EOF'
{
  "schema_version": 1,
  "workspace_name": "c3b_mcp_ws",
  "default_format": "sexpr",
  "modules": [
    { "name": "mcp_mod", "path": "modules/mcp_mod.telos" }
  ]
}
EOF

cat > "$C3B_MCP_DIR/ws/modules/mcp_mod.telos" <<'EOF'
(module "mcp_mod"
  (ir_version 10)
  (fn "fn:add_pos" (name "add_pos") (export_c true) (vis public)
    (params (a i64) (b i64)) (ret i64) (effects)
    (requires (gte (var a) (i64 0)) (lte (var a) (i64 100))
              (gte (var b) (i64 0)) (lte (var b) (i64 100)))
    (ensures (eq (var result) (add (var a) (var b))))
    (body (ret (add (var a) (var b)))))
  (test "t_add_pos" (target "fn:add_pos") (args (i64 20) (i64 22)) (expect (i64 42)))
)
EOF

python3 - "$OUT_DIR/telos_stage2" "$C3B_MCP_DIR" <<'PY'
import json, os, select, signal, subprocess, sys, threading, time

stage2, base_dir = sys.argv[1], sys.argv[2]
ws_dir = os.path.join(base_dir, "ws")
mod_path = os.path.join(ws_dir, "modules", "mcp_mod.telos")
mod_src = open(mod_path, "r", encoding="utf-8").read()
bad_vc_src = '(module "bad_vc" (ir_version 10) (fn "fn:bad" (name "bad") (vis public) (params (a i64) (b i64)) (ret i64) (effects) (body (ret (div (var a) (var b))))))'

def _on_alarm(signum, frame):
    raise TimeoutError("C3B-4/4 MCP harness exceeded global 120s watchdog")

signal.signal(signal.SIGALRM, _on_alarm)
signal.alarm(120)

class McpClient:
    def __init__(self, argv, err_log_path):
        self.err_file = open(err_log_path, "wb")
        self.proc = subprocess.Popen(
            argv,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=self.err_file,
        )
        self.buf = bytearray()

    def send_raw(self, data, timeout=30.0):
        exc = []
        def _writer():
            try:
                self.proc.stdin.write(data)
                self.proc.stdin.flush()
            except Exception as e:
                exc.append(e)
        t = threading.Thread(target=_writer, daemon=True)
        t.start()
        t.join(timeout=timeout)
        if t.is_alive():
            raise TimeoutError(f"send_raw timed out after {timeout}s ({len(data)} bytes)")
        if exc:
            raise exc[0]

    def send_rpc(self, obj, timeout=30.0):
        self.send_raw((json.dumps(obj, separators=(",", ":")) + "\n").encode("utf-8"), timeout=timeout)

    def recv_rpc(self, timeout=30.0):
        fd = self.proc.stdout.fileno()
        deadline = time.monotonic() + timeout
        while True:
            nl = self.buf.find(b"\n")
            if nl >= 0:
                line = bytes(self.buf[:nl])
                del self.buf[:nl + 1]
                return json.loads(line.decode("utf-8"))
            rem = deadline - time.monotonic()
            if rem <= 0:
                raise TimeoutError(f"timed out waiting for MCP response ({timeout}s)")
            r, _, _ = select.select([fd], [], [], rem)
            if not r:
                raise TimeoutError(f"timed out waiting for MCP response ({timeout}s)")
            chunk = os.read(fd, 65536)
            if not chunk:
                raise EOFError("EOF while waiting for MCP response")
            self.buf.extend(chunk)

    def assert_silent(self, wait_s=0.15):
        assert not self.buf, f"unexpected buffered stdout bytes: {bytes(self.buf)!r}"
        fd = self.proc.stdout.fileno()
        r, _, _ = select.select([fd], [], [], wait_s)
        assert not r, "unexpected stdout bytes emitted on silent notification!"

    def call_tool(self, rid, name, args):
        self.send_rpc({"jsonrpc": "2.0", "id": rid, "method": "tools/call", "params": {"name": name, "arguments": args}})
        resp = self.recv_rpc()
        assert resp["jsonrpc"] == "2.0" and resp["id"] == rid and "result" in resp, resp
        res = resp["result"]
        payload = json.loads(res["content"][0]["text"])
        return res, payload

    def finish_and_assert_clean(self):
        self.proc.stdin.close()
        rc = self.proc.wait(timeout=10)
        assert rc == 0, f"MCP server exited with non-zero rc={rc}"

    def close(self):
        try:
            if self.proc.poll() is None:
                self.proc.kill()
                self.proc.wait(timeout=5)
        finally:
            for stream in (self.proc.stdin, self.proc.stdout, self.err_file):
                try:
                    if stream and not stream.closed:
                        stream.close()
                except Exception:
                    pass

try:
    # 1. Alias test: --stdio handles initialize + silent notifications/initialized + ping
    c_alias = McpClient([stage2, "--stdio"], os.path.join(base_dir, "mcp_alias_stderr.log"))
    try:
        c_alias.send_rpc({"jsonrpc": "2.0", "id": "init-alias", "method": "initialize", "params": {"protocolVersion": "2024-11-05"}})
        r = c_alias.recv_rpc()
        assert r["id"] == "init-alias" and r["result"]["protocolVersion"] == "2024-11-05" and r["result"]["serverInfo"]["name"] == "telos"
        c_alias.send_rpc({"jsonrpc": "2.0", "method": "notifications/initialized"})
        c_alias.assert_silent()
        c_alias.send_rpc({"jsonrpc": "2.0", "id": 99, "method": "ping"})
        r2 = c_alias.recv_rpc()
        assert r2 == {"jsonrpc": "2.0", "id": 99, "result": {}}, f"notification leaked or bad ping: {r2}"
        c_alias.finish_and_assert_clean()
    finally:
        c_alias.close()

    # 2. Full 11-tool + protocol/security harness on `mcp --stdio`
    c = McpClient([stage2, "mcp", "--stdio"], os.path.join(base_dir, "mcp_main_stderr.log"))
    try:
        # initialize
        c.send_rpc({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"protocolVersion": "2024-11-05"}})
        r = c.recv_rpc()
        assert r["id"] == 1 and r["result"]["protocolVersion"] == "2024-11-05" and r["result"]["serverInfo"]["name"] == "telos"

        # silent notifications/initialized (0 bytes emitted before next response)
        c.send_rpc({"jsonrpc": "2.0", "method": "notifications/initialized"})
        c.assert_silent()

        # ping with int & string IDs
        c.send_rpc({"jsonrpc": "2.0", "id": 2, "method": "ping"})
        assert c.recv_rpc() == {"jsonrpc": "2.0", "id": 2, "result": {}}
        c.send_rpc({"jsonrpc": "2.0", "id": "str-ping", "method": "ping"})
        assert c.recv_rpc() == {"jsonrpc": "2.0", "id": "str-ping", "result": {}}

        # resources/list & resources/read
        c.send_rpc({"jsonrpc": "2.0", "id": 3, "method": "resources/list"})
        rl = c.recv_rpc()
        assert any(res["uri"] == "telos://schema/ir-v10" for res in rl["result"]["resources"]), rl
        c.send_rpc({"jsonrpc": "2.0", "id": 4, "method": "resources/read", "params": {"uri": "telos://schema/ir-v10"}})
        rr = c.recv_rpc()
        assert rr["result"]["contents"][0]["uri"] == "telos://schema/ir-v10" and len(rr["result"]["contents"][0]["text"]) > 100

        # tools/list -> exact 11 tools
        c.send_rpc({"jsonrpc": "2.0", "id": 5, "method": "tools/list"})
        tl = c.recv_rpc()
        expected_tools = {
            "telos_get_schema", "telos_convert_format", "telos_verify", "telos_run_tests",
            "telos_build_native", "telos_ws_status", "telos_ws_verify", "telos_ws_build",
            "telos_ws_sync", "telos_ws_lock", "telos_explain_contracts",
        }
        got_tools = {t["name"] for t in tl["result"]["tools"]}
        assert len(tl["result"]["tools"]) == 11 and got_tools == expected_tools, f"got {got_tools}"

        # Tool 1: telos_get_schema
        res, pay = c.call_tool(10, "telos_get_schema", {"format": "sexpr"})
        assert not res["isError"] and pay["ok"] is True and pay["ir_version"] == 10 and len(pay["schema"]) > 100

        # Tool 2: telos_convert_format
        res, pay = c.call_tool(11, "telos_convert_format", {"source": mod_src, "to": "json"})
        assert not res["isError"] and pay["ok"] is True and json.loads(pay["output"])["module_name"] == "mcp_mod"

        # Tool 3: telos_verify
        res, pay = c.call_tool(12, "telos_verify", {"source": mod_src})
        assert not res["isError"] and pay["ok"] is True and pay["vc_checks_passed"] >= 1

        # Tool 4: telos_run_tests (ZERO stdout pollution verified by clean JSON-RPC frame + captured PASS output!)
        res, pay = c.call_tool(13, "telos_run_tests", {"source": mod_src})
        assert not res["isError"] and pay["ok"] is True and pay["exit_code"] == 0 and pay["tests_count"] == 1
        assert "PASS" in pay["output"] and "1/1 passed" in pay["output"], f"unexpected test output: {pay['output']!r}"

        # Tool 5: telos_build_native (.ll, .o, .h)
        bn_ll = os.path.join(base_dir, "bn.ll")
        bn_o  = os.path.join(base_dir, "bn.o")
        bn_h  = os.path.join(base_dir, "bn.h")
        res, pay = c.call_tool(14, "telos_build_native", {
            "source": mod_src, "opt_level": "O2", "emit_ir": bn_ll, "emit_obj": bn_o, "emit_header": bn_h
        })
        assert not res["isError"] and pay["ok"] is True
        for fp in (bn_ll, bn_o, bn_h):
            assert os.path.isfile(fp) and os.path.getsize(fp) > 0, f"missing artifact {fp}"

        # Tool 6: telos_ws_status
        res, pay = c.call_tool(15, "telos_ws_status", {"dir": ws_dir})
        assert not res["isError"] and pay["ok"] is True and pay["workspace_name"] == "c3b_mcp_ws"

        # Tool 7: telos_ws_verify
        res, pay = c.call_tool(16, "telos_ws_verify", {"dir": ws_dir})
        assert not res["isError"] and pay["ok"] is True and pay["ordered_module_names"] == ["mcp_mod"]

        # Tool 8: telos_ws_build (.o, .h)
        wb_o = os.path.join(base_dir, "wb.o")
        wb_h = os.path.join(base_dir, "wb.h")
        res, pay = c.call_tool(17, "telos_ws_build", {"dir": ws_dir, "opt_level": "O2", "emit_obj": wb_o, "emit_header": wb_h})
        assert not res["isError"] and pay["ok"] is True
        assert os.path.getsize(wb_o) > 0 and os.path.getsize(wb_h) > 0

        # Tool 9: telos_ws_sync
        res, pay = c.call_tool(18, "telos_ws_sync", {"dir": ws_dir, "rebuild": False})
        assert not res["isError"] and pay["ok"] is True

        # Tool 10: telos_ws_lock (write + check ok)
        res, pay = c.call_tool(19, "telos_ws_lock", {"dir": ws_dir, "check": False})
        assert not res["isError"] and pay["ok"] is True
        res, pay = c.call_tool(20, "telos_ws_lock", {"dir": ws_dir, "check": True})
        assert not res["isError"] and pay["ok"] is True and pay["in_sync"] is True

        # Tool 11: telos_explain_contracts (real Z3 witnesses)
        res, pay = c.call_tool(21, "telos_explain_contracts", {"dir": ws_dir})
        assert not res["isError"] and pay["ok"] is True and len(pay["functions"]) == 1
        assert pay["functions"][0]["strength"] == "strong" and len(pay["functions"][0]["valid_examples"]) >= 2

        # --- Fail-closed protocol & security errors ---
        # Malformed JSON -> -32700
        c.send_raw(b"{bad json\n")
        e = c.recv_rpc()
        assert e["error"]["code"] == -32700 and e["id"] is None, e

        # Invalid Request (missing jsonrpc 2.0) -> -32600 (echoing request id 30)
        c.send_rpc({"jsonrpc": "1.0", "id": 30, "method": "ping"})
        e = c.recv_rpc()
        assert e["error"]["code"] == -32600 and e["id"] == 30, e

        # Depth 65 -> -32700
        c.send_raw((("[" * 65) + "0" + ("]" * 65) + "\n").encode("utf-8"))
        e = c.recv_rpc()
        assert e["error"]["code"] == -32700 and e["id"] is None, e

        # Oversize >4 MiB line -> -32600 AND server stays alive for subsequent ping
        c.send_raw(b'{"jsonrpc":"2.0","id":31,"method":"ping","x":"' + (b"A" * (4 * 1024 * 1024 + 128)) + b'"}\n')
        e = c.recv_rpc()
        assert e["error"]["code"] == -32600 and e["id"] is None, e
        c.send_rpc({"jsonrpc": "2.0", "id": 32, "method": "ping"})
        assert c.recv_rpc() == {"jsonrpc": "2.0", "id": 32, "result": {}}

        # Unknown method -> -32601
        c.send_rpc({"jsonrpc": "2.0", "id": 33, "method": "no/such/method"})
        e = c.recv_rpc()
        assert e["error"]["code"] == -32601 and e["id"] == 33, e

        # Unknown tool -> -32602
        c.send_rpc({"jsonrpc": "2.0", "id": 34, "method": "tools/call", "params": {"name": "no_such_tool", "arguments": {}}})
        e = c.recv_rpc()
        assert e["error"]["code"] == -32602 and e["id"] == 34, e

        # Primitive params -> -32602
        c.send_rpc({"jsonrpc": "2.0", "id": 35, "method": "tools/call", "params": 42})
        e = c.recv_rpc()
        assert e["error"]["code"] == -32602 and e["id"] == 35, e

        # Bad VC in telos_verify & telos_build_native (no artifact emitted!)
        res, pay = c.call_tool(36, "telos_verify", {"source": bad_vc_src})
        assert res["isError"] is True and pay["ok"] is False and pay["report"]["vc_checks_failed"] >= 1, pay
        bad_ll = os.path.join(base_dir, "must_not_exist.ll")
        res, pay = c.call_tool(37, "telos_build_native", {"source": bad_vc_src, "emit_ir": bad_ll})
        assert res["isError"] is True and pay["ok"] is False and pay["report"]["vc_checks_failed"] >= 1 and not os.path.exists(bad_ll), pay

        # Path & argument security rejections (assert exact validator error messages!)
        res, pay = c.call_tool(38, "telos_build_native", {"source": mod_src, "emit_exe": os.path.join(base_dir, "x\u0000-wrapper")})
        assert res["isError"] is True and pay["ok"] is False and "invalid path for 'emit_exe'" in pay.get("error", ""), pay
        res, pay = c.call_tool(39, "telos_build_native", {"source": mod_src, "emit_exe": "-"})
        assert res["isError"] is True and pay["ok"] is False and "invalid path for 'emit_exe'" in pay.get("error", ""), pay
        res, pay = c.call_tool(40, "telos_ws_status", {"dir": ""})
        assert res["isError"] is True and pay["ok"] is False and "invalid 'dir' path" in pay.get("error", ""), pay
        res, pay = c.call_tool(41, "telos_build_native", {"source": mod_src, "opt_level": "O1", "emit_ir": bad_ll})
        assert res["isError"] is True and pay["ok"] is False and "invalid opt_level" in pay.get("error", "") and not os.path.exists(bad_ll), pay

        # Lockfile drift on telos_ws_lock (check: true)
        with open(mod_path, "a", encoding="utf-8") as mf:
            mf.write("\n;; mcp drift check\n")
        res, pay = c.call_tool(42, "telos_ws_lock", {"dir": ws_dir, "check": True})
        assert res["isError"] is True and pay["ok"] is False and pay["in_sync"] is False, pay

        c.finish_and_assert_clean()
        print("OK: MCP stdio server (mcp --stdio & --stdio) verified across all 11 tools + protocol & security error gates")
    finally:
        c.close()
finally:
    signal.alarm(0)
PY

echo "=== Milestone D1 Red-Team Soundness, Borrow, Drop & CT Regression Suite ==="
python3 - "$OUT_DIR/telos_stage2" <<'PY'
import sys, subprocess, tempfile, os, json

TELOS = sys.argv[1]

neg_probes = [
    ("P1_INT_MIN_DIV", "signed_overflow", '(module "p" (ir_version 10) (fn "fn:f" (name "f") (vis public) (params (a i64) (b i64)) (ret i64) (effects) (requires (neq (var b) (i64 0))) (body (ret (div (var a) (var b))))))'),
    ("P1B_INT_MIN_NO_REQ", "signed_overflow", '(module "p" (ir_version 10) (fn "fn:f" (name "f") (vis public) (params (a i64) (b i64)) (ret i64) (effects) (body (if (eq (var b) (i64 0)) (then (ret (i64 0)))) (ret (div (var a) (var b))))))'),
    ("P2_SHIFT_UB", "signed_overflow", '(module "p" (ir_version 10) (fn "fn:f" (name "f") (vis public) (params (x i64)) (ret i64) (effects) (ensures (eq (var result) (i64 0))) (body (ret (<< (var x) (i64 64))))))'),
    ("P4_UNCHECKED_REC", "loop_term", '(module "p" (ir_version 10) (fn "fn:f" (name "f") (vis public) (params (x i64)) (ret i64) (effects) (ensures (bool false)) (body (ret (call "fn:f" (var x))))))'),
    ("P5_MUTUAL_REC", "loop_term", '(module "p" (ir_version 10) (fn "fn:a" (name "a") (vis public) (params (x i64)) (ret i64) (effects) (ensures (bool false)) (body (ret (call "fn:b" (var x))))) (fn "fn:b" (name "b") (vis public) (params (x i64)) (ret i64) (effects) (ensures (bool false)) (body (ret (call "fn:a" (var x))))))'),
    ("P5B_MUTUAL_REC_BAD_DEC", "loop_term", '(module "p" (ir_version 10) (fn "fn:a" (name "a") (vis public) (params (x i64)) (ret i64) (effects) (requires (gte (var x) (i64 0))) (decreases (var x)) (body (ret (call "fn:b" (var x))))) (fn "fn:b" (name "b") (vis public) (params (x i64)) (ret i64) (effects) (requires (gte (var x) (i64 0))) (decreases (var x)) (body (ret (call "fn:a" (var x))))))'),
    ("P6_FN_ADDR_REQ", "contract", '(module "p" (ir_version 10) (fn "fn:t" (name "t") (vis public) (params (x i64)) (ret i64) (effects) (requires (gt (var x) (i64 0))) (body (ret (div (i64 10) (var x))))) (fn "fn:c" (name "c") (vis public) (params) (ret i64) (effects) (body (let fp (fn_ptr (params i64) (ret i64) (effects)) (fn_addr "fn:t")) (ret (call_indirect (var fp) (i64 0))))))'),
    ("P7_MUT_REF_SCOPED", "contract", '(module "p" (ir_version 10) (fn "fn:f" (name "f") (vis public) (params) (ret i64) (effects read_mem write_mem) (ensures (eq (var result) (i64 1))) (body (let x i64 (i64 1)) (if (bool true) (then (let r (mut_ref i64) (mut_ref x)) (deref_set r (i64 99)))) (ret (var x)))))'),
    ("P8_UNWRAP_ERR_AS_OK", "contract", '(module "p" (ir_version 10) (fn "fn:f" (name "f") (vis public) (params) (ret i64) (effects) (body (let r (result i64 i32) (err i64 i32 (i32 7))) (ret (unwrap_ok (var r))))))'),
    ("P9_VACUOUS_REQ", "contract", '(module "p" (ir_version 10) (fn "fn:f" (name "f") (vis public) (params (x i64)) (ret i64) (effects) (requires (and (gt (var x) (i64 5)) (lt (var x) (i64 3)))) (ensures (eq (var result) (i64 42))) (body (ret (i64 0)))))'),
    ("P10_TAUT_ENS", "contract", '(module "p" (ir_version 10) (fn "fn:f" (name "f") (vis public) (params (x i64)) (ret i64) (effects) (ensures (bool true)) (body (ret (var x)))))'),
    ("E1_AMBIG_VEC_CLEAR", "borrow_conflict", '(module "p" (ir_version 10) (fn "fn:f" (name "f") (vis public) (params (c bool)) (ret i64) (effects read_mem write_mem alloc) (body (let v1 (vec i64) (vec_new i64)) (expr (vec_push (var v1) (i64 1))) (let v2 (vec i64) (vec_new i64)) (if (bool true) (then (let r (mut_ref (vec i64)) (mut_ref v1)) (if (var c) (then (set r (mut_ref v2))) (else)) (vec_clear (var r)))) (ret (vec_get (var v1) (i64 0))))))'),
    ("E3_IMPURE_ENS_FN_ADDR", "loop_term", '(module "p" (ir_version 10) (fn "fn:f" (name "f") (vis public) (params (x i64)) (ret i64) (effects read_mem) (ensures (bool false)) (body (let fp (fn_ptr (params i64) (ret i64) (effects read_mem)) (fn_addr "fn:f")) (ret (call_indirect (var fp) (var x))))))'),
    ("B1_ST_SET_ALIAS_MUT_REF", "borrow_conflict", '(module "p" (ir_version 10) (fn "fn:f" (name "f") (vis public) (params) (ret i64) (effects read_mem write_mem) (body (let x i64 (i64 1)) (let y i64 (i64 2)) (let r (mut_ref i64) (mut_ref x)) (set r (mut_ref y)) (let r2 (mut_ref i64) (mut_ref y)) (deref_set r (i64 3)) (deref_set r2 (i64 4)) (ret (i64 0)))))'),
    ("B2_ST_SET_STACK_UAF", "escaping_borrow", '(module "p" (ir_version 10) (fn "fn:f" (name "f") (vis public) (params) (ret i64) (effects read_mem write_mem) (body (let x i64 (i64 1)) (let r (mut_ref i64) (mut_ref x)) (if (bool true) (then (let y i64 (i64 5)) (set r (mut_ref y)))) (ret (deref (var r))))))'),
    ("B3_STRUCT_BORROW", "escaping_borrow", '(module "p" (ir_version 10) (struct "S" (vis public) (field p (mut_ref i64))) (fn "fn:f" (name "f") (vis public) (params) (ret i64) (effects read_mem write_mem) (body (let x i64 (i64 1)) (let s (struct "S") (struct_init "S" (mut_ref x))) (ret (var x)))))'),
    ("B3B_CONTAINER_BORROW_OK", "escaping_borrow", '(module "p" (ir_version 10) (fn "fn:f" (name "f") (vis public) (params) (ret i64) (effects read_mem write_mem) (body (let x i64 (i64 1)) (let r (result (mut_ref i64) i32) (ok (mut_ref i64) i32 (mut_ref x))) (ret (var x)))))'),
    ("B4_VAR_ADDR_MUT_ALIAS", "borrow_conflict", '(module "p" (ir_version 10) (fn "fn:f" (name "f") (vis public) (params) (ret i64) (effects read_mem write_mem ffi) (body (let x i64 (i64 1)) (let p (handle "RawBuf") (var_addr_mut x)) (let r (mut_ref i64) (mut_ref x)) (deref_set r (i64 2)) (ret (i64 0)))))'),
    ("B4B_LOCK_GUARD_REBIND", "borrow_conflict", '(module "p" (ir_version 10) (fn "fn:f" (name "f") (vis public) (params) (ret i64) (effects read_mem write_mem lock) (body (let m (mutex i64) (mutex_new i64 (i64 0))) (let y i64 (i64 1)) (with_lock (var m) g (set g (mut_ref y)) (with_lock (var m) g2 (deref_set g2 (i64 2)))) (ret (i64 0)))))'),
    ("B4C_BRANCH_BORROW_REBIND", "borrow_conflict", '(module "p" (ir_version 10) (fn "fn:f" (name "f") (vis public) (params (c bool)) (ret i64) (effects read_mem write_mem) (body (let x i64 (i64 1)) (let y i64 (i64 2)) (let r (mut_ref i64) (mut_ref x)) (if (var c) (then (set r (mut_ref y)))) (let r2 (mut_ref i64) (mut_ref x)) (deref_set r2 (i64 3)) (ret (deref (var r))))))'),
    ("B5_ARC_CLONE_LOCK_REENT", "borrow_conflict", '(module "p" (ir_version 10) (fn "fn:f" (name "f") (vis public) (params) (ret i64) (effects read_mem write_mem alloc lock) (body (let ar (result (arc (mutex i64)) i32) (arc_new (mutex i64) (mutex_new i64 (i64 0)))) (match (var ar) (arm "Ok" a (let b (arc (mutex i64)) (arc_clone (var a))) (let c (arc (mutex i64)) (var b)) (with_lock (arc_deref (var a)) g1 (with_lock (arc_deref (var c)) g2 (deref_set g2 (i64 1))))) (arm "Err" _ )) (ret (i64 0)))))'),
    ("CT1_RAW_PTR_SECRET_LEN", "ct_violation", '(module "p" (ir_version 10) (fn "fn:f" (name "f") (vis public) (constant_time true) (params (h (handle "Raw")) (n i64 (secret true))) (ret i64) (effects read_mem ffi) (requires (gte (var n) (i64 0))) (body (let sl (slice u8) (raw_ptr_as_slice (var h) (var n))) (let k i64 (slice_len (var sl))) (if (eq (var k) (i64 0)) (then (ret (i64 1)))) (ret (i64 0)))))'),
    ("CT2_VEC_TRUNC_SECRET_LEN", "ct_violation", '(module "p" (ir_version 10) (fn "fn:f" (name "f") (vis public) (constant_time true) (params (n i64 (secret true))) (ret i64) (effects read_mem write_mem alloc) (body (let v (vec u8) (vec_new u8)) (vec_truncate (var v) (var n)) (ret (vec_len (var v))))))'),
    ("CT3_NON_CT_SECRET_PARAM", "ct_violation", '(module "p" (ir_version 10) (fn "fn:f" (name "f") (vis public) (params (s i64 (secret true))) (ret i64) (effects) (body (if (eq (var s) (i64 0)) (then (ret (i64 1)))) (ret (i64 0)))))'),
    ("CT4_MUT_REF_TAINT_BACKFLOW", "ct_violation", '(module "p" (ir_version 10) (fn "fn:f" (name "f") (vis public) (constant_time true) (params (s i64 (secret true))) (ret i64) (effects read_mem write_mem) (body (let x i64 (i64 0)) (if (bool true) (then (let r (mut_ref i64) (mut_ref x)) (deref_set r (var s)))) (if (eq (var x) (i64 0)) (then (ret (i64 1)))) (ret (i64 0)))))'),
    ("CT5_SHADOW_MUT_REF_BACKFLOW", "ct_violation", '(module "p" (ir_version 10) (fn "fn:f" (name "f") (vis public) (constant_time true) (params (s i64 (secret true))) (ret i64) (effects read_mem write_mem) (body (let x i64 (i64 0)) (if (bool true) (then (let x (mut_ref i64) (mut_ref x)) (deref_set x (var s)))) (if (eq (var x) (i64 0)) (then (ret (i64 1)))) (ret (i64 0)))))'),
    ("CT6_VEC_SLICE_ALIAS_BACKFLOW", "ct_violation", '(module "p" (ir_version 10) (fn "fn:f" (name "f") (vis public) (constant_time true) (params (s u8 (secret true))) (ret i64) (effects read_mem write_mem alloc) (body (let v (vec u8) (vec_new u8)) (expr (vec_push (var v) (cast u8 (i32 0)))) (if (bool true) (then (let sl (mut_slice u8) (vec_as_mut_slice (var v))) (slice_set sl (i64 0) (var s)))) (if (eq (vec_get (var v) (i64 0)) (cast u8 (i32 0))) (then (ret (i64 1)))) (ret (i64 0)))))'),
    ("CT7_REBIND_MUT_REF_BACKFLOW", "ct_violation", '(module "p" (ir_version 10) (fn "fn:f" (name "f") (vis public) (constant_time true) (params (s i64 (secret true))) (ret i64) (effects read_mem write_mem) (body (let x i64 (i64 0)) (let y i64 (i64 0)) (if (bool true) (then (let r (mut_ref i64) (mut_ref y)) (set r (mut_ref x)) (deref_set r (var s)))) (if (eq (var x) (i64 0)) (then (ret (i64 1)))) (ret (i64 0)))))'),
]

for name, want_code, src in neg_probes:
    with tempfile.TemporaryDirectory() as d:
        os.makedirs(os.path.join(d, "modules"))
        with open(os.path.join(d, "telos.workspace.json"), "w") as f:
            json.dump({"schema_version": 1, "workspace_name": "d1", "default_format": "sexpr", "modules": [{"name": "p", "path": "modules/p.telos"}]}, f)
        with open(os.path.join(d, "modules/p.telos"), "w") as f:
            f.write(src)
        p = subprocess.run([TELOS, "ws", "verify", "--dir", d, "--no-cache", "--json"], capture_output=True, text=True)
        j = json.loads(p.stdout)
        codes = [x["code"] for x in j["diagnostics"]]
        assert j["ok"] is False and want_code in codes, f"{name}: expected {want_code}, got ok={j['ok']} codes={codes}"

# Positive IR lowering checks: P3 saturating fptosi, B6 merge_moved_or synthetic else drop, B7 vec_truncate drop loop
def emit_ir(src):
    with tempfile.TemporaryDirectory() as d:
        os.makedirs(os.path.join(d, "modules"))
        with open(os.path.join(d, "telos.workspace.json"), "w") as f:
            json.dump({"schema_version": 1, "workspace_name": "d1ir", "default_format": "sexpr", "modules": [{"name": "p", "path": "modules/p.telos"}]}, f)
        with open(os.path.join(d, "modules/p.telos"), "w") as f:
            f.write(src)
        ll = os.path.join(d, "out.ll")
        p = subprocess.run([TELOS, "ws", "build", "--dir", d, "--no-cache", "--emit-ir", ll], capture_output=True, text=True)
        assert p.returncode == 0, p.stderr
        return open(ll).read()

ir_p3 = emit_ir('(module "p" (ir_version 10) (fn "fn:f" (name "f") (export_c true) (vis public) (params (x f64)) (ret i64) (effects) (body (ret (cast i64 (var x))))))')
assert "@llvm.fptosi.sat.i64.f64" in ir_p3 and " = fptosi " not in ir_p3

ir_b6 = emit_ir('(module "p" (ir_version 10) (fn "fn:sink" (name "sink") (vis public) (params (v (vec u8))) (ret void) (effects read_mem write_mem alloc) (body (ret))) (fn "fn:f" (name "f") (export_c true) (vis public) (params (c bool)) (ret void) (effects read_mem write_mem alloc) (body (let v (vec u8) (vec_new u8)) (if (var c) (then (expr (call "fn:sink" (var v))))) (ret))))')
s6 = ir_b6.find("define internal void @__telos_m0_f(")
f6 = ir_b6[s6:ir_b6.find("\n}\n", s6)]
assert "call void @__telos_drop_vec(" in f6, f6

ir_b7 = emit_ir('(module "p" (ir_version 10) (fn "fn:f" (name "f") (export_c true) (vis public) (params (n i64)) (ret void) (effects read_mem write_mem alloc) (body (let v (vec (vec u8)) (vec_new (vec u8))) (vec_truncate (var v) (var n)) (ret))))')
s7 = ir_b7.find("define internal void @__telos_m0_f(")
f7 = ir_b7[s7:ir_b7.find("\n}\n", s7)]
assert f7.count("call void @__telos_drop_vec(") >= 3, f7

ir_b8 = emit_ir('(module "p" (ir_version 10) (fn "fn:sink" (name "sink") (vis public) (params (v (vec u8))) (ret void) (effects read_mem write_mem alloc) (body (ret))) (fn "fn:f" (name "f") (export_c true) (vis public) (params (r (result i64 i32))) (ret void) (effects read_mem write_mem alloc) (body (let v (vec u8) (vec_new u8)) (match (var r) (arm "Ok" _ (expr (call "fn:sink" (var v)))) (arm "Err" _ )) (ret))))')
s8 = ir_b8.find("define internal void @__telos_m0_f(")
f8 = ir_b8[s8:ir_b8.find("\n}\n", s8)]
assert "call void @__telos_drop_vec(" in f8, f8

print(f"OK: Milestone D1 red-team soundness regression suite ({len(neg_probes)} negative + 4 IR lowering checks passed)")
PY

echo "=== [D2] MCP --allow-unkeyed, Fail-Closed CLI Flags & Live ZMQ CDC Regression ==="
python3 - "$OUT_DIR/telos_stage2" <<'PY'
import ctypes, json, os, subprocess, sys, tempfile

TELOS = sys.argv[1]

# 1. MCP --stdio --allow-unkeyed compatibility (both flag orders) & extra-arg rejection
for cmd in [
    [TELOS, "mcp", "--stdio", "--allow-unkeyed"],
    [TELOS, "mcp", "--allow-unkeyed", "--stdio"],
    [TELOS, "--stdio", "--allow-unkeyed"],
    [TELOS, "--allow-unkeyed", "--stdio"],
    [TELOS, "mcp", "--stdio"],
]:
    p = subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    try:
        req = (
            json.dumps({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}}) + "\n" +
            json.dumps({"jsonrpc": "2.0", "id": 2, "method": "tools/list", "params": {}}) + "\n"
        )
        out, err = p.communicate(req, timeout=10)
    except Exception:
        p.kill()
        p.wait()
        raise
    assert p.returncode == 0, f"{cmd} rc={p.returncode} err={err}"
    lines = [json.loads(l) for l in out.strip().splitlines()]
    assert len(lines) == 2 and len(lines[1]["result"]["tools"]) == 11, lines

# 2. Fail-closed CLI flag checks
with tempfile.TemporaryDirectory(dir="/tmp", prefix="t_d2_") as d:
    os.makedirs(os.path.join(d, "modules"))
    with open(os.path.join(d, "telos.workspace.json"), "w") as f:
        json.dump({"schema_version": 1, "workspace_name": "d2ws", "default_format": "sexpr", "modules": [{"name": "m", "path": "modules/m.telos"}]}, f)
    with open(os.path.join(d, "modules/m.telos"), "w") as f:
        f.write('(module "m" (ir_version 10) (fn "fn:id" (name "id") (vis public) (params (x i64)) (ret i64) (effects) (body (ret (var x)))))')

    for bad_cmd, expect in [
        ([TELOS, "mcp", "--stdio", "--bogus"], "unexpected extra argument"),
        ([TELOS, "mcp", "--stdio", "--stdio"], "duplicate --stdio"),
        ([TELOS, "--stdio", "--bogus"], "unexpected extra argument"),
        ([TELOS, "ws", "verify", "--dir", d, "--allow-unkeyed"], "--allow-unkeyed"),
        ([TELOS, "ws", "verify", "--dir", d, "--with-mutations"], "only valid for"),
        ([TELOS, "ws", "explain", "--dir", d, "--max-mutants", "0"], "invalid --max-mutants"),
        ([TELOS, "ws", "verify", "--dir", d, "--lto"], "--lto is only valid for build"),
        ([TELOS, "ws", "verify", "--dir", d, "--no-strict-dead-branches"], "--no-strict-dead-branches"),
    ]:
        r = subprocess.run(bad_cmd, capture_output=True, text=True, timeout=10)
        assert r.returncode != 0 and expect in r.stderr, f"{bad_cmd}: rc={r.returncode} err={r.stderr}"

    # 3. Live TELOS_CDC_PUB_ENDPOINT ZMQ PUB/SUB round-trip (when libzmq.so.5 is installed)
    zmq = None
    for libname in ("libzmq.so.5", "libzmq.so"):
        try:
            zmq = ctypes.CDLL(libname)
            break
        except OSError:
            pass
    if zmq is not None:
        zmq.zmq_ctx_new.restype = ctypes.c_void_p
        zmq.zmq_socket.argtypes = [ctypes.c_void_p, ctypes.c_int]
        zmq.zmq_socket.restype = ctypes.c_void_p
        zmq.zmq_setsockopt.argtypes = [ctypes.c_void_p, ctypes.c_int, ctypes.c_void_p, ctypes.c_size_t]
        zmq.zmq_bind.argtypes = [ctypes.c_void_p, ctypes.c_char_p]
        zmq.zmq_recv.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_size_t, ctypes.c_int]
        zmq.zmq_close.argtypes = [ctypes.c_void_p]
        zmq.zmq_ctx_term.argtypes = [ctypes.c_void_p]

        ctx = zmq.zmq_ctx_new()
        sub = zmq.zmq_socket(ctx, 2)  # ZMQ_SUB
        proc = None
        try:
            linger0 = ctypes.c_int(0)
            zmq.zmq_setsockopt(sub, 17, ctypes.byref(linger0), 4)  # ZMQ_LINGER = 0
            zmq.zmq_setsockopt(sub, 6, b"graph.", 6)  # ZMQ_SUBSCRIBE
            rcvto = ctypes.c_int(5000)
            zmq.zmq_setsockopt(sub, 27, ctypes.byref(rcvto), 4)  # ZMQ_RCVTIMEO
            ep = f"ipc://{d}/cdc.sock".encode()
            assert zmq.zmq_bind(sub, ep) == 0, "zmq_bind failed"

            env = dict(os.environ)
            env["TELOS_CDC_PUB_ENDPOINT"] = "connect:" + ep.decode()
            proc = subprocess.Popen([TELOS, "ws", "verify", "--dir", d, "--no-cache"], env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)

            frames = []
            buf = ctypes.create_string_buffer(4096)
            for _ in range(12):
                n1 = zmq.zmq_recv(sub, buf, 4096, 0)
                if n1 < 0:
                    break
                assert 0 < n1 <= 4096, f"truncated topic n1={n1}"
                topic = buf.raw[:n1].decode("utf-8", "replace")
                n2 = zmq.zmq_recv(sub, buf, 4096, 0)
                assert 0 < n2 <= 4096, f"bad payload n2={n2}"
                ev = json.loads(buf.raw[:n2].decode("utf-8"))
                frames.append((topic, ev))
                if len(frames) >= 3:
                    break
            _, perr = proc.communicate(timeout=30)
            assert proc.returncode == 0, perr
            proc = None
        finally:
            if proc is not None:
                proc.kill()
                proc.wait()
            if sub:
                zmq.zmq_close(sub)
            if ctx:
                zmq.zmq_ctx_term(ctx)

        keys = [ev.get("key") for _, ev in frames]
        assert "telos:ws:session" in keys, keys
        assert "telos:z3:proving:m" in keys, keys
        assert "telos:z3:result:m" in keys, keys
        assert frames[0][1]["hlc"]["wall"] > 1577836800000, f"expected Unix epoch ms, got {frames[0][1]['hlc']}"
        print(f"OK: Milestone D2 MCP/CLI/CDC regression passed ({len(frames)} live ZMQ CDC events verified)")
    else:
        print("OK: Milestone D2 MCP/CLI regression passed (libzmq absent; ZMQ CDC test skipped)")
PY

echo "=== [D3] Parallel Z3 Determinism, Lock-Order Deadlock Cycle, Dead-Code & Mutation Auditing ==="
python3 - "${OUT_DIR}/telos_stage2" "$(dirname "${SELF_DIR}")/stdlib" <<'PY'
import hashlib, json, os, subprocess, sys, tempfile

TELOS, STDLIB = sys.argv[1], sys.argv[2]

# 1. Parallel Z3 determinism: TELOS_Z3_JOBS=1 vs TELOS_Z3_JOBS=4 must emit bit-for-bit identical LLVM IR
with tempfile.TemporaryDirectory(dir="/tmp", prefix="t_d3_det_") as d:
    ir1, ir4 = os.path.join(d, "s1.ll"), os.path.join(d, "s4.ll")
    for jobs, out_p in [("1", ir1), ("4", ir4)]:
        env = dict(os.environ)
        env["TELOS_Z3_JOBS"] = jobs
        r = subprocess.run([TELOS, "ws", "build", "--dir", STDLIB, "--no-cache", "-O2", "--emit-ir", out_p],
                           env=env, capture_output=True, text=True, timeout=60)
        assert r.returncode == 0, f"jobs={jobs} failed: {r.stderr}"
    h1 = hashlib.sha256(open(ir1, "rb").read()).hexdigest()
    h4 = hashlib.sha256(open(ir4, "rb").read()).hexdigest()
    assert h1 == h4, f"Parallel Z3 non-determinism: {h1} != {h4}"

def verify_src(src):
    with tempfile.TemporaryDirectory(dir="/tmp", prefix="t_d3_sg_") as d:
        os.makedirs(os.path.join(d, "modules"))
        open(os.path.join(d, "telos.workspace.json"), "w").write(json.dumps({
            "schema_version": 1, "workspace_name": "sg", "default_format": "sexpr",
            "modules": [{"name": "m", "path": "modules/m.telos"}]
        }))
        open(os.path.join(d, "modules/m.telos"), "w").write(src)
        return subprocess.run([TELOS, "ws", "verify", "--dir", d, "--no-cache"], capture_output=True, text=True, timeout=30)

# 2. Interprocedural AB-BA lock-order deadlock cycle
r_ab = verify_src("""(module "m" (ir_version 10)
  (struct "S" (vis public) (field a (mutex i64)) (field b (mutex i64)))
  (fn "fn:lock_b" (name "lock_b") (vis private) (params (s (arc (struct "S")))) (ret i64) (effects read_mem write_mem lock)
    (body (with_lock (field (arc_deref (var s)) b) gb (ret (i64 1)))))
  (fn "fn:lock_a" (name "lock_a") (vis private) (params (s (arc (struct "S")))) (ret i64) (effects read_mem write_mem lock)
    (body (with_lock (field (arc_deref (var s)) a) ga (ret (i64 2)))))
  (fn "fn:f1" (name "f1") (vis public) (params (s (arc (struct "S")))) (ret i64) (effects read_mem write_mem lock)
    (body (let c (arc (struct "S")) (arc_clone (var s)))
          (with_lock (field (arc_deref (var s)) a) ga (ret (call "fn:lock_b" (var c))))))
  (fn "fn:f2" (name "f2") (vis public) (params (s (arc (struct "S")))) (ret i64) (effects read_mem write_mem lock)
    (body (let c (arc (struct "S")) (arc_clone (var s)))
          (with_lock (field (arc_deref (var s)) b) gb (ret (call "fn:lock_a" (var c)))))))""")
assert r_ab.returncode != 0 and "lock-order deadlock cycle" in r_ab.stderr, f"AB-BA missed: {r_ab.stderr}"

# 3. Consistent lock order passes
r_ok = verify_src("""(module "m" (ir_version 10)
  (struct "S" (vis public) (field a (mutex i64)) (field b (mutex i64)))
  (fn "fn:lb" (name "lb") (vis private) (params (s (arc (struct "S")))) (ret i64) (effects read_mem write_mem lock)
    (body (with_lock (field (arc_deref (var s)) b) gb (ret (i64 1)))))
  (fn "fn:f1" (name "f1") (vis public) (params (s (arc (struct "S")))) (ret i64) (effects read_mem write_mem lock)
    (body (let c (arc (struct "S")) (arc_clone (var s))) (with_lock (field (arc_deref (var s)) a) ga (ret (call "fn:lb" (var c)))))))""")
assert r_ok.returncode == 0, f"consistent lock order rejected: {r_ok.stderr}"

# 4. Unreachable code after return & constant-condition dead branch
r_ur = verify_src('(module "m" (ir_version 10) (fn "fn:d" (name "d") (vis public) (params (x i64)) (ret i64) (effects) (body (ret (var x)) (let y i64 (i64 1)))))')
assert r_ur.returncode != 0 and "unreachable code after return" in r_ur.stderr, f"unreachable missed: {r_ur.stderr}"
r_db = verify_src('(module "m" (ir_version 10) (fn "fn:d" (name "d") (vis public) (params (x i64)) (ret i64) (effects) (body (if (bool false) (then (ret (i64 0)))) (ret (var x)))))')
assert r_db.returncode != 0 and "constant-condition dead branch" in r_db.stderr, f"dead branch missed: {r_db.stderr}"

# 5. Z3 mutation auditing via ws explain --with-mutations
with tempfile.TemporaryDirectory(dir="/tmp", prefix="t_d3_mut_") as d:
    os.makedirs(os.path.join(d, "modules"))
    open(os.path.join(d, "telos.workspace.json"), "w").write(json.dumps({
        "schema_version": 1, "workspace_name": "mutws", "default_format": "sexpr",
        "modules": [{"name": "m", "path": "modules/m.telos"}]
    }))
    open(os.path.join(d, "modules/m.telos"), "w").write("""(module "m" (ir_version 10)
      (fn "fn:strong_inc" (name "strong_inc") (vis public) (params (x i64)) (ret i64)
        (requires (gte (var x) (i64 0)) (lte (var x) (i64 100)))
        (ensures (eq (var result) (add (var x) (i64 1))))
        (effects) (body (ret (add (var x) (i64 1)))))
      (fn "fn:weak_inc" (name "weak_inc") (vis public) (params (x i64)) (ret i64)
        (requires (gte (var x) (i64 10)) (lte (var x) (i64 100)))
        (ensures (gte (var result) (i64 0)))
        (effects) (body (ret (add (var x) (i64 1))))))""")
    rm = subprocess.run([TELOS, "ws", "explain", "--dir", d, "--with-mutations", "--max-mutants", "8", "--json"],
                        capture_output=True, text=True, timeout=30)
    assert rm.returncode == 0, f"explain --with-mutations failed: {rm.stderr}"
    doc = json.loads(rm.stdout)
    fns = {f["fn_name"]: f for f in doc["functions"]}
    st, wk = fns["strong_inc"], fns["weak_inc"]
    assert st["mutations_audited"] is True and st["total_mutants"] >= 2 and st["killed_by_contract"] == st["total_mutants"] and not st["ambiguity_questions"]
    assert wk["mutations_audited"] is True and wk["total_mutants"] >= 2 and wk["killed_by_contract"] < wk["total_mutants"] and len(wk["ambiguity_questions"]) >= 1

    # Single-file explain accepts both --with-mutations and --max-mutants
    rm_single = subprocess.run([TELOS, "explain", "--input", os.path.join(d, "modules/m.telos"), "--with-mutations", "--max-mutants", "4", "--json"],
                               capture_output=True, text=True, timeout=30)
    assert rm_single.returncode == 0, f"single-file explain --with-mutations --max-mutants failed: {rm_single.stderr}"

    # Baseline-failing function skips mutation audit instead of falsely claiming 100% kill rate
    bad_p = os.path.join(d, "bad.telos")
    open(bad_p, "w").write("""(module "bad" (ir_version 10)
      (fn "fn:broken" (name "broken") (vis public) (params (x i64)) (ret i64)
        (requires (gte (var x) (i64 0)) (lte (var x) (i64 10)))
        (ensures (eq (var result) (add (var x) (i64 99))))
        (effects) (body (ret (add (var x) (i64 1))))))""")
    rm_bad = subprocess.run([TELOS, "explain", "--input", bad_p, "--with-mutations", "--max-mutants", "4", "--json"],
                            capture_output=True, text=True, timeout=30)
    assert rm_bad.returncode == 0, f"baseline-fail explain rc={rm_bad.returncode} err={rm_bad.stderr}"
    bf = json.loads(rm_bad.stdout)["functions"][0]
    assert bf["mutations_audited"] is True and bf["total_mutants"] == 0 and bf["killed_by_contract"] == 0
    assert any("Baseline function failed Z3" in q["question_text"] for q in bf["ambiguity_questions"]), bf

# 6. No spurious cycle diagnostic for acyclic lock c -> a when a <-> b has a cycle
r_gray = verify_src("""(module "m" (ir_version 10)
  (struct "S" (vis public) (field a (mutex i64)) (field b (mutex i64)) (field c (mutex i64)))
  (fn "fn:la" (name "la") (vis private) (params (s (arc (struct "S")))) (ret i64) (effects read_mem write_mem lock)
    (body (with_lock (field (arc_deref (var s)) a) g (ret (i64 1)))))
  (fn "fn:lb" (name "lb") (vis private) (params (s (arc (struct "S")))) (ret i64) (effects read_mem write_mem lock)
    (body (with_lock (field (arc_deref (var s)) b) g (ret (i64 1)))))
  (fn "fn:f1" (name "f1") (vis public) (params (s (arc (struct "S")))) (ret i64) (effects read_mem write_mem lock)
    (body (let x (arc (struct "S")) (arc_clone (var s))) (with_lock (field (arc_deref (var s)) a) g (ret (call "fn:lb" (var x))))))
  (fn "fn:f2" (name "f2") (vis public) (params (s (arc (struct "S")))) (ret i64) (effects read_mem write_mem lock)
    (body (let x (arc (struct "S")) (arc_clone (var s))) (with_lock (field (arc_deref (var s)) b) g (ret (call "fn:la" (var x))))))
  (fn "fn:f3" (name "f3") (vis public) (params (s (arc (struct "S")))) (ret i64) (effects read_mem write_mem lock)
    (body (let x (arc (struct "S")) (arc_clone (var s))) (with_lock (field (arc_deref (var s)) c) g (ret (call "fn:la" (var x)))))))""")
assert r_gray.returncode != 0 and "lock-order deadlock cycle" in r_gray.stderr
assert "S.c -> " not in r_gray.stderr, f"spurious gray-node cycle reported: {r_gray.stderr}"
print("OK: Milestone D3 parallel Z3 determinism, static gates & Z3 mutation auditing passed")
PY

echo "=== [E1] Concrete Witness Evaluation, Structured SpecAmbiguity, Test Mutant Killing & Module Size Guard ==="
python3 - "${OUT_DIR}/telos_stage3" "${SELF_DIR}" <<'PY'
import glob, json, os, subprocess, sys, tempfile

TELOS, SELF_DIR = sys.argv[1], sys.argv[2]

def make_ws(d, src):
    os.makedirs(os.path.join(d, "modules"), exist_ok=True)
    with open(os.path.join(d, "telos.workspace.json"), "w") as f:
        json.dump({
            "schema_version": 1, "workspace_name": "e1_test", "default_format": "sexpr",
            "modules": [{"name": "m", "path": "modules/m.telos"}]
        }, f)
    with open(os.path.join(d, "modules/m.telos"), "w") as f:
        f.write(src)

# E1.1: Concrete witness evaluation (loops & helper calls + negative non-scalar/impure/rejected check)
with tempfile.TemporaryDirectory(dir="/tmp", prefix="t_e1_1_") as d:
    src_e11 = """(module "m" (ir_version 10)
      (fn "fn:step_add" (name "step_add") (vis private) (params (a i64) (b i64)) (ret i64)
        (requires (gte (var a) (i64 0)) (lte (var a) (i64 1000)) (gte (var b) (i64 0)) (lte (var b) (i64 100)))
        (ensures (eq (var result) (add (var a) (var b))))
        (effects)
        (body (ret (add (var a) (var b)))))
      (fn "fn:sum_to_n" (name "sum_to_n") (vis public) (params (n i64)) (ret i64)
        (requires (gte (var n) (i64 1)) (lte (var n) (i64 10)))
        (ensures (gte (var result) (i64 1)))
        (effects)
        (body
          (let i i64 (i64 1))
          (let acc i64 (i64 0))
          (while (lte (var i) (var n))
            (invariant (gte (var i) (i64 1)) (lte (var i) (add (var n) (i64 1)))
                       (gte (var acc) (i64 0)) (lte (var acc) (mul (var i) (i64 10)))
                       (or (eq (var i) (i64 1)) (gte (var acc) (i64 1))))
            (decreases (sub (add (var n) (i64 1)) (var i)))
            (body
              (set acc (call "fn:step_add" (var acc) (var i)))
              (set i (add (var i) (i64 1)))))
          (ret (var acc))))
      (fn "fn:impure_scalar" (name "impure_scalar") (vis public) (params (x i64)) (ret i64)
        (requires (gte (var x) (i64 0)) (lte (var x) (i64 100)))
        (ensures (gte (var result) (i64 0)))
        (effects io)
        (body (ret (var x))))
      (fn "fn:slice_first" (name "slice_first") (vis public) (params (s (slice u8))) (ret i64)
        (requires (gt (slice_len (var s)) (i64 0)))
        (ensures (gte (var result) (i64 0)))
        (effects read_mem)
        (body (ret (cast i64 (slice_index (var s) (i64 0)))))))"""
    make_ws(d, src_e11)
    rv = subprocess.run([TELOS, "ws", "verify", "--dir", d, "--no-cache"], capture_output=True, text=True, timeout=30)
    assert rv.returncode == 0, f"E1.1 verify failed: {rv.stderr}"
    rj = subprocess.run([TELOS, "ws", "explain", "--dir", d, "--json"], capture_output=True, text=True, timeout=30)
    assert rj.returncode == 0, f"E1.1 explain json failed: {rj.stderr}"
    fns = {f["fn_name"]: f for f in json.loads(rj.stdout)["functions"]}

    sf = fns["sum_to_n"]
    assert len(sf["valid_examples"]) >= 2, sf
    for ex in sf["valid_examples"]:
        assert ex["evaluated_jit"] is True, ex
        n_val = int(ex["args"][0]["value"])
        want = str(n_val * (n_val + 1) // 2)
        assert ex["observed_output"] == want, f"n={n_val}: want {want}, got {ex}"
    assert len(sf["rejected_examples"]) >= 1, sf
    for rex in sf["rejected_examples"]:
        assert rex["evaluated_jit"] is False and rex["observed_output"] == "", rex

    for neg_name in ("impure_scalar", "slice_first"):
        nf = fns[neg_name]
        assert len(nf["valid_examples"]) >= 1, nf
        for ex in nf["valid_examples"] + nf["rejected_examples"]:
            assert ex["evaluated_jit"] is False and ex["observed_output"] == "", f"{neg_name}: {ex}"

    rmd = subprocess.run([TELOS, "ws", "explain", "--dir", d, "--markdown"], capture_output=True, text=True, timeout=30)
    assert rmd.returncode == 0, f"E1.1 explain md failed: {rmd.stderr}"
    assert "| Kind | Inputs | Observed Output |" in rmd.stdout, rmd.stdout
    sample_out = sf["valid_examples"][0]["observed_output"]
    assert f"| `{sample_out}` |" in rmd.stdout, rmd.stdout

# E1.2: Structured SpecAmbiguity + (test ...) mutant killing + strength promotion (clamp_pos)
with tempfile.TemporaryDirectory(dir="/tmp", prefix="t_e1_2_") as d:
    src_e12 = """(module "m" (ir_version 10)
      (fn "fn:clamp_pos" (name "clamp_pos") (vis public) (params (x i64)) (ret i64)
        (requires (gte (var x) (i64 -100)) (lte (var x) (i64 100)))
        (ensures (gte (var result) (i64 0)))
        (effects)
        (body
          (if (lt (var x) (i64 0))
            (then (ret (i64 0)))
            (else (ret (var x)))))))"""
    make_ws(d, src_e12)
    r1 = subprocess.run([TELOS, "ws", "explain", "--dir", d, "--with-mutations", "--max-mutants", "16", "--json"],
                        capture_output=True, text=True, timeout=30)
    assert r1.returncode == 0, f"E1.2 explain before failed: {r1.stderr}"
    f1 = json.loads(r1.stdout)["functions"][0]
    assert f1["mutations_audited"] is True, f1
    assert f1["strength"] == "partial", f1
    qs = f1["ambiguity_questions"]
    assert len(qs) >= 1, f1
    req_q_keys = {
        "mutant_id", "operator_name", "line", "question_text",
        "current_output", "mutant_output", "original_sexpr", "mutated_sexpr",
        "suggested_test_sexpr",
    }
    for q in qs:
        assert set(q.keys()) == req_q_keys, q
        assert q["mutant_id"] != "" and q["operator_name"] != "", q
        assert isinstance(q["line"], int) and q["line"] > 0, q
        assert q["question_text"] != "", q
        assert q["current_output"] != "" and q["mutant_output"] != "" and q["current_output"] != q["mutant_output"], q
        assert q["original_sexpr"] != "" and q["mutated_sexpr"] != "", q
        assert q["suggested_test_sexpr"].startswith("(test "), q
        assert q["operator_name"] != "lt -> lte", f"equivalent mutant lt -> lte leaked: {q}"

    tests_str = "\n  ".join(q["suggested_test_sexpr"] for q in qs)
    src_e12_pinned = src_e12.rstrip()[:-1] + "\n  " + tests_str + "\n)"
    make_ws(d, src_e12_pinned)
    rv2 = subprocess.run([TELOS, "ws", "verify", "--dir", d, "--no-cache"], capture_output=True, text=True, timeout=30)
    assert rv2.returncode == 0, f"E1.2 pinned verify failed: {rv2.stderr}"
    r2 = subprocess.run([TELOS, "ws", "explain", "--dir", d, "--with-mutations", "--max-mutants", "16", "--json"],
                        capture_output=True, text=True, timeout=30)
    assert r2.returncode == 0, f"E1.2 explain after failed: {r2.stderr}"
    f2 = json.loads(r2.stdout)["functions"][0]
    assert f2["mutations_audited"] is True, f2
    assert f2["killed_by_test"] >= 1, f2
    assert f2["ambiguity_questions"] == [], f2
    assert f2["strength"] == "strong", f2

# E1.3: Edge-case soundness checks
with tempfile.TemporaryDirectory(dir="/tmp", prefix="t_e1_3_") as d:
    src_e13 = """(module "m" (ir_version 10)
      (struct "Pair" (vis private) (field a i64) (field b i64))
      (fn "fn:uncon_inc" (name "uncon_inc") (vis public) (params (x i64)) (ret i64)
        (requires (gte (var x) (i64 0)) (lte (var x) (i64 100)))
        (effects)
        (body (ret (add (var x) (i64 1)))))
      (fn "fn:partial_id" (name "partial_id") (vis public) (params (x i64)) (ret i64)
        (requires (gte (var x) (i64 0)) (lte (var x) (i64 100)))
        (ensures (gte (var result) (i64 0)))
        (effects)
        (body (ret (var x))))
      (fn "fn:struct_body_fn" (name "struct_body_fn") (vis public) (params (x i64)) (ret i64)
        (requires (gte (var x) (i64 10)) (lte (var x) (i64 100)))
        (ensures (gte (var result) (i64 0)))
        (effects)
        (body
          (let p (struct "Pair") (struct_init "Pair" (var x) (i64 1)))
          (ret (add (field (var p) a) (field (var p) b)))))
      (fn "fn:baseline_broken" (name "baseline_broken") (vis public) (params (x i64)) (ret i64)
        (requires (gte (var x) (i64 0)) (lte (var x) (i64 10)))
        (ensures (eq (var result) (add (var x) (i64 99))))
        (effects)
        (body (ret (add (var x) (i64 1))))))"""
    make_ws(d, src_e13)
    r3 = subprocess.run([TELOS, "ws", "explain", "--dir", d, "--with-mutations", "--max-mutants", "8", "--json"],
                        capture_output=True, text=True, timeout=30)
    assert r3.returncode == 0, f"E1.3 explain failed: {r3.stderr}"
    fns3 = {f["fn_name"]: f for f in json.loads(r3.stdout)["functions"]}

    u = fns3["uncon_inc"]
    assert u["mutations_audited"] is True and u["total_mutants"] >= 1 and u["strength"] == "unconstrained", u

    p = fns3["partial_id"]
    assert p["mutations_audited"] is True and p["total_mutants"] == 0 and p["strength"] == "partial", p

    sb = fns3["struct_body_fn"]
    assert sb["mutations_audited"] is True and len(sb["ambiguity_questions"]) >= 1, sb
    assert all(q["mutant_output"] == "survived Z3" for q in sb["ambiguity_questions"]), sb

    bf = fns3["baseline_broken"]
    assert bf["mutations_audited"] is True and bf["total_mutants"] == 0, bf
    assert len(bf["ambiguity_questions"]) == 1 and bf["ambiguity_questions"][0]["mutant_id"] == "baseline_fail", bf
    assert "SpecAmbiguity" not in bf["strength_reason"], bf

# E1.4: Module size guard (< 85,000 bytes per self/modules/*.telos)
mods = sorted(glob.glob(os.path.join(SELF_DIR, "modules", "*.telos")))
assert len(mods) > 0, "no self modules found"
max_sz, max_name = 0, ""
for mp in mods:
    sz = os.path.getsize(mp)
    assert sz < 85000, f"module {os.path.basename(mp)} exceeds 85000 bytes: {sz}"
    if sz > max_sz:
        max_sz, max_name = sz, os.path.basename(mp)

print(f"OK: Track E1 witness eval, structured SpecAmbiguity, soundness guards & module size guard ({len(mods)} modules, max {max_name}={max_sz} B)")
PY

echo "=== [G1] SMT Arrays (QF_ABV/AUFBV), Ghost forall/old, Soundness & HIPAA/Morphe Proof Showcases ==="
python3 - "${OUT_DIR}/telos_stage3" <<'PY'
import json, os, subprocess, sys, tempfile

TELOS = sys.argv[1]

def write_mod(d, name, src):
    p = os.path.join(d, f"{name}.telos")
    with open(p, "w") as f:
        f.write(src)
    return p

def run_verify(d, name, src, timeout=30):
    p = write_mod(d, name, src)
    r = subprocess.run([TELOS, "verify", "--input", p, "--no-cache", "--json"],
                       capture_output=True, text=True, timeout=timeout)
    try:
        data = json.loads(r.stdout) if r.stdout.strip().startswith("{") else {}
    except json.JSONDecodeError:
        data = {}
    return r, data

def assert_ok(d, name, src, timeout=30):
    r, data = run_verify(d, name, src, timeout=timeout)
    assert r.returncode == 0 and data.get("ok") is True, (
        f"[{name}] expected ok=True, rc={r.returncode}\nstdout={r.stdout}\nstderr={r.stderr}"
    )
    return data

def assert_fail_stage(d, name, src, stage, code=None, timeout=30):
    r, data = run_verify(d, name, src, timeout=timeout)
    diags = data.get("diagnostics", [])
    ok_stage = any(
        dg.get("stage") == stage and (code is None or dg.get("code") == code)
        for dg in diags
    )
    assert r.returncode > 0 and data.get("ok") is False and ok_stage, (
        f"[{name}] expected fail stage={stage} code={code}, rc={r.returncode}, diags={diags}\n"
        f"stdout={r.stdout}\nstderr={r.stderr}"
    )
    return data

with tempfile.TemporaryDirectory(dir="/tmp", prefix="t_g1_") as d:
    # =========================================================================
    # G1.1: Ghost Syntax, Malformed Parse Rejections, Typechecking & Round-Trip
    # =========================================================================
    src_g11_rt = """(module "g11_rt" (ir_version 10)
      (fn "fn:zero_prefix" (name "zero_prefix") (vis public)
        (params (buf (mut_slice u8)) (n i64)) (ret void)
        (requires
          (gte (var n) (i64 0))
          (lte (var n) (slice_len (var buf)))
          (forall (k i64) (range (i64 0) (var n)) (gte (cast i64 (slice_index (var buf) (var k))) (i64 0))))
        (ensures
          (forall (i i64) (range (i64 0) (var n)) (eq (slice_index (var buf) (var i)) (cast u8 (i32 0))))
          (forall (j i64) (range (var n) (slice_len (var buf)))
            (eq (slice_index (var buf) (var j)) (old (slice_index (var buf) (var j))))))
        (effects read_mem write_mem)
        (body
          (let i i64 (i64 0))
          (while (lt (var i) (var n))
            (invariant
              (gte (var i) (i64 0))
              (lte (var i) (var n))
              (forall (k i64) (range (i64 0) (var i)) (eq (slice_index (var buf) (var k)) (cast u8 (i32 0))))
              (forall (j i64) (range (var i) (slice_len (var buf)))
                (eq (slice_index (var buf) (var j)) (old (slice_index (var buf) (var j))))))
            (decreases (sub (var n) (var i)))
            (body
              (slice_set buf (var i) (cast u8 (i32 0)))
              (set i (add (var i) (i64 1)))))
          (ret))))"""

    # 1. Lossless fmt --to json -> fmt --to sexpr -> fmt --to json byte-for-byte round-trip
    p_rt = write_mod(d, "g11_rt", src_g11_rt)
    r_j1 = subprocess.run([TELOS, "fmt", "--input", p_rt, "--to", "json"], capture_output=True, text=True, timeout=30)
    assert r_j1.returncode == 0, f"fmt --to json (1) failed: {r_j1.stderr}"
    p_j1 = os.path.join(d, "g11_rt.1.json")
    with open(p_j1, "w") as f:
        f.write(r_j1.stdout)
    r_sx = subprocess.run([TELOS, "fmt", "--input", p_j1, "--to", "sexpr"], capture_output=True, text=True, timeout=30)
    assert r_sx.returncode == 0, f"fmt --to sexpr failed: {r_sx.stderr}"
    assert "(forall (" in r_sx.stdout and "(old (slice_index" in r_sx.stdout, r_sx.stdout
    p_sx = os.path.join(d, "g11_rt.2.telos")
    with open(p_sx, "w") as f:
        f.write(r_sx.stdout)
    r_j2 = subprocess.run([TELOS, "fmt", "--input", p_sx, "--to", "json"], capture_output=True, text=True, timeout=30)
    assert r_j2.returncode == 0, f"fmt --to json (2) failed: {r_j2.stderr}"
    assert r_j1.stdout == r_j2.stdout, "fmt json->sexpr->json round-trip mismatch"

    # Also verify round-tripped module (confirms old(param) inside while invariant IS allowed)
    assert_ok(d, "g11_rt_verify", r_sx.stdout)

    # 2. Malformed parse rejections via fmt & verify --json
    for bad_name, bad_src in [
        ("g11_bad_ty", '(module "m" (ir_version 10) (fn "fn:f" (name "f") (vis public) (params (s (slice u8))) (ret void) (requires (forall (i u8) (range (i64 0) (slice_len (var s))) (bool true))) (effects) (body (ret))))'),
        ("g11_bad_in", '(module "m" (ir_version 10) (fn "fn:f" (name "f") (vis public) (params (s (slice u8))) (ret void) (requires (forall (i i64) (in (i64 0) (slice_len (var s))) (bool true))) (effects) (body (ret))))'),
    ]:
        pb = write_mod(d, bad_name, bad_src)
        rb = subprocess.run([TELOS, "fmt", "--input", pb, "--to", "json"], capture_output=True, text=True, timeout=30)
        assert rb.returncode > 0 and rb.stderr.strip(), (
            f"[{bad_name}] expected fmt parse error (rc>0 & non-empty stderr), rc={rb.returncode}, stderr={rb.stderr!r}"
        )
        assert_fail_stage(d, bad_name + "_verify", bad_src, "parse", code="parse_err")

    # 3. explain --json renders "for all i in [0, n): ..." and "old(...)" and non-tautological strength
    src_g11_exp = """(module "g11_exp" (ir_version 10)
      (fn "fn:keep_frame" (name "keep_frame") (vis public)
        (params (buf (mut_slice u8)) (n i64)) (ret void)
        (requires (gte (var n) (i64 0)) (lte (var n) (slice_len (var buf))))
        (ensures
          (forall (i i64) (range (i64 0) (var n))
            (eq (slice_index (var buf) (var i)) (old (slice_index (var buf) (var i))))))
        (effects read_mem)
        (body (ret))))"""
    p_exp = write_mod(d, "g11_exp", src_g11_exp)
    rexp = subprocess.run([TELOS, "explain", "--input", p_exp, "--json"], capture_output=True, text=True, timeout=30)
    assert rexp.returncode == 0, f"explain --json failed: {rexp.stderr}"
    f_exp = json.loads(rexp.stdout)["functions"][0]
    ens_text = " ".join(f_exp.get("ensures_english", []))
    assert "for all i in [0, n): buf[i] == old(buf[i])" in ens_text, f"missing forall/old rendering in explain: {f_exp}"
    strength = f_exp.get("strength")
    assert isinstance(strength, str) and strength and strength != "tautological", (
        f"frame-preserving mut_slice invalid or tautological strength: {f_exp}"
    )

    # 4. Negative typechecker rejections (rc != 0, stage == "type", code == "type_mismatch")
    tc_neg_cases = [
        ("g11_tc_forall_body", """(module "m" (ir_version 10)
          (fn "fn:f" (name "f") (vis public) (params (s (slice u8))) (ret bool) (effects read_mem)
            (body (ret (forall (i i64) (range (i64 0) (slice_len (var s))) (bool true))))))"""),
        ("g11_tc_old_body", """(module "m" (ir_version 10)
          (fn "fn:f" (name "f") (vis public) (params (x i64)) (ret i64) (effects)
            (body (ret (old (var x))))))"""),
        ("g11_tc_old_req", """(module "m" (ir_version 10)
          (fn "fn:f" (name "f") (vis public) (params (x i64)) (ret i64)
            (requires (eq (old (var x)) (i64 0)))
            (effects)
            (body (ret (var x)))))"""),
        ("g11_tc_old_local_inv", """(module "m" (ir_version 10)
          (fn "fn:f" (name "f") (vis public) (params (n i64)) (ret i64)
            (requires (gte (var n) (i64 0)))
            (effects)
            (body
              (let loc i64 (i64 0))
              (while (lt (var loc) (var n))
                (invariant (gte (var loc) (i64 0)) (lte (var loc) (var n)) (eq (old (var loc)) (i64 0)))
                (decreases (sub (var n) (var loc)))
                (body (set loc (add (var loc) (i64 1)))))
              (ret (var loc)))))"""),
        ("g11_tc_nested_old", """(module "m" (ir_version 10)
          (fn "fn:f" (name "f") (vis public) (params (x i64)) (ret i64)
            (ensures (eq (var result) (old (old (var x)))))
            (effects)
            (body (ret (var x)))))"""),
        ("g11_tc_old_result", """(module "m" (ir_version 10)
          (fn "fn:f" (name "f") (vis public) (params (x i64)) (ret i64)
            (ensures (eq (var result) (old (var result))))
            (effects)
            (body (ret (var x)))))"""),
    ]
    for name, src in tc_neg_cases:
        assert_fail_stage(d, name, src, "type", code="type_mismatch")

    # =========================================================================
    # G1.2: Quantifier-Free QF_ABV Array Proofs (Positive & Negative Soundness)
    # =========================================================================
    src_g12_pos = """(module "g12_pos" (ir_version 10)
      ;; 1. slice_set -> slice_index
      (fn "fn:set_read" (name "set_read") (vis public)
        (params (s (mut_slice u8))) (ret u8)
        (requires (gte (slice_len (var s)) (i64 2)))
        (ensures
          (eq (slice_index (var s) (i64 1)) (cast u8 (i32 77)))
          (eq (var result) (cast u8 (i32 77))))
        (effects read_mem write_mem)
        (body
          (slice_set s (i64 1) (cast u8 (i32 77)))
          (ret (slice_index (var s) (i64 1)))))

      ;; 2. slice_store_u32_le -> slice_load_u32_le and slice_store_u16_be -> slice_load_u16_be
      (fn "fn:endian_rt" (name "endian_rt") (vis public)
        (params (s (mut_slice u8)) (v32 u32) (v16 u16)) (ret void)
        (requires (gte (slice_len (var s)) (i64 6)))
        (ensures
          (eq (slice_load_u32_le (var s) (i64 0)) (var v32))
          (eq (slice_load_u16_be (var s) (i64 4)) (cast u32 (var v16))))
        (effects read_mem write_mem)
        (body
          (slice_store_u32_le s (i64 0) (var v32))
          (slice_store_u16_be s (i64 4) (var v16))
          (ret)))

      ;; 3. stack_buf_zero all-zeros + buf_as_mut_slice + subslice offset view
      (fn "fn:buf_subslice" (name "buf_subslice") (vis public)
        (params (out (mut_slice u8))) (ret void)
        (requires (gte (slice_len (var out)) (i64 3)))
        (ensures
          (eq (slice_index (var out) (i64 0)) (cast u8 (i32 0)))
          (eq (slice_index (var out) (i64 1)) (cast u8 (i32 99)))
          (eq (slice_index (var out) (i64 2)) (cast u8 (i32 0))))
        (effects read_mem write_mem)
        (body
          (let b (stack_buf u8 8) (stack_buf_zero u8 8))
          (let z0 u8 (slice_index (buf_as_slice b) (i64 7)))
          (if (bool true)
            (then
              (let ms (mut_slice u8) (buf_as_mut_slice b))
              (slice_set ms (i64 3) (cast u8 (i32 99)))))
          (let sub (slice u8) (subslice (buf_as_slice b) (i64 2) (i64 4)))
          (slice_set out (i64 0) (var z0))
          (slice_set out (i64 1) (slice_index (var sub) (i64 1)))
          (slice_set out (i64 2) (slice_index (var sub) (i64 0)))
          (ret)))

      ;; 4. strz_as_slice literal byte equality ("MRPH")
      (fn "fn:magic_bytes" (name "magic_bytes") (vis public)
        (params (out (mut_slice u8))) (ret void)
        (requires (gte (slice_len (var out)) (i64 4)))
        (ensures
          (eq (slice_index (var out) (i64 0)) (cast u8 (i32 77)))
          (eq (slice_index (var out) (i64 1)) (cast u8 (i32 82)))
          (eq (slice_index (var out) (i64 2)) (cast u8 (i32 80)))
          (eq (slice_index (var out) (i64 3)) (cast u8 (i32 72))))
        (effects read_mem write_mem)
        (body
          (let m (slice u8) (strz_as_slice (str_z "MRPH")))
          (slice_set out (i64 0) (slice_index (var m) (i64 0)))
          (slice_set out (i64 1) (slice_index (var m) (i64 1)))
          (slice_set out (i64 2) (slice_index (var m) (i64 2)))
          (slice_set out (i64 3) (slice_index (var m) (i64 3)))
          (ret)))

      ;; 5. if/else array ite merge + match_result alias preservation
      (fn "fn:if_match_merge" (name "if_match_merge") (vis public)
        (params (flag bool) (r (result i64 i32)) (out (mut_slice u8))) (ret void)
        (requires (gte (slice_len (var out)) (i64 3)))
        (ensures
          (or (and (var flag) (eq (slice_index (var out) (i64 0)) (cast u8 (i32 10))))
              (and (not (var flag)) (eq (slice_index (var out) (i64 0)) (cast u8 (i32 20)))))
          (eq (slice_index (var out) (i64 1)) (cast u8 (i32 55)))
          (eq (slice_index (var out) (i64 2)) (cast u8 (i32 0))))
        (effects read_mem write_mem)
        (body
          (let b (stack_buf u8 4) (stack_buf_zero u8 4))
          (if (var flag)
            (then (slice_set b (i64 0) (cast u8 (i32 10))))
            (else (slice_set b (i64 0) (cast u8 (i32 20)))))
          (let mb (stack_buf u8 4) (stack_buf_zero u8 4))
          (match (var r)
            (arm "Ok" v
              (let ms (mut_slice u8) (buf_as_mut_slice mb))
              (slice_set ms (i64 1) (cast u8 (i32 55))))
            (arm "Err" e
              (let ms2 (mut_slice u8) (buf_as_mut_slice mb))
              (slice_set ms2 (i64 1) (cast u8 (i32 55)))))
          (slice_set out (i64 0) (slice_index (buf_as_slice b) (i64 0)))
          (slice_set out (i64 1) (slice_index (buf_as_slice mb) (i64 1)))
          (slice_set out (i64 2) (slice_index (buf_as_slice mb) (i64 0)))
          (ret)))

      ;; 6. By-value stack_buf copy isolation (b1[0] == 0 && b2[0] == 42)
      (fn "fn:buf_copy_iso" (name "buf_copy_iso") (vis public)
        (params (out (mut_slice u8))) (ret void)
        (requires (gte (slice_len (var out)) (i64 2)))
        (ensures
          (eq (slice_index (var out) (i64 0)) (cast u8 (i32 0)))
          (eq (slice_index (var out) (i64 1)) (cast u8 (i32 42))))
        (effects read_mem write_mem)
        (body
          (let b1 (stack_buf u8 4) (stack_buf_zero u8 4))
          (let b2 (stack_buf u8 4) (var b1))
          (slice_set b2 (i64 0) (cast u8 (i32 42)))
          (slice_set out (i64 0) (slice_index (buf_as_slice b1) (i64 0)))
          (slice_set out (i64 1) (slice_index (buf_as_slice b2) (i64 0)))
          (ret))))"""
    assert_ok(d, "g12_pos", src_g12_pos)

    # G1.2 Negative soundness proofs (ALL MUST fail with rc != 0, stage == "vc", code == "contract")
    g12_neg_cases = [
        # 1. Wrong byte value after slice_set
        ("g12_neg_wrong_val", """(module "m" (ir_version 10)
          (fn "fn:f" (name "f") (vis public) (params (s (mut_slice u8))) (ret void)
            (requires (gte (slice_len (var s)) (i64 2)))
            (ensures (eq (slice_index (var s) (i64 0)) (cast u8 (i32 78))))
            (effects read_mem write_mem)
            (body (slice_set s (i64 0) (cast u8 (i32 77))) (ret))))"""),

        # 2. Wrong endianness (slice_store_u32_le 0x01020304 -> byte 0 is 0x04, NOT 0x01)
        ("g12_neg_wrong_endian", """(module "m" (ir_version 10)
          (fn "fn:f" (name "f") (vis public) (params (s (mut_slice u8))) (ret void)
            (requires (gte (slice_len (var s)) (i64 4)))
            (ensures (eq (slice_index (var s) (i64 0)) (cast u8 (i32 1))))
            (effects read_mem write_mem)
            (body
              (slice_store_u32_le s (i64 0) (u32 16909060))
              (ret))))"""),

        # 3. Post-loop array claim without loop invariant (verifies while-loop slice havoc is sound)
        ("g12_neg_loop_havoc", """(module "m" (ir_version 10)
          (fn "fn:f" (name "f") (vis public) (params (s (mut_slice u8)) (n i64)) (ret void)
            (requires (gte (var n) (i64 0)) (lte (var n) (slice_len (var s))) (gte (slice_len (var s)) (i64 1)))
            (ensures (eq (slice_index (var s) (i64 0)) (cast u8 (i32 9))))
            (effects read_mem write_mem)
            (body
              (slice_set s (i64 0) (cast u8 (i32 9)))
              (let i i64 (i64 0))
              (while (lt (var i) (var n))
                (invariant (gte (var i) (i64 0)) (lte (var i) (var n)))
                (decreases (sub (var n) (var i)))
                (body
                  (slice_set s (var i) (cast u8 (i32 1)))
                  (set i (add (var i) (i64 1)))))
              (ret))))"""),

        # 4. Local (let ms (mut_slice u8) (buf_as_mut_slice b)) (slice_set ms ...) inside while loop cannot prove stale b[0]
        ("g12_neg_loop_local_alias", """(module "m" (ir_version 10)
          (fn "fn:f" (name "f") (vis public) (params (n i64) (out (mut_slice u8))) (ret void)
            (requires (gte (var n) (i64 0)) (lte (var n) (i64 4)) (gte (slice_len (var out)) (i64 1)))
            (ensures (eq (slice_index (var out) (i64 0)) (cast u8 (i32 0))))
            (effects read_mem write_mem)
            (body
              (let b (stack_buf u8 4) (stack_buf_zero u8 4))
              (let i i64 (i64 0))
              (while (lt (var i) (var n))
                (invariant (gte (var i) (i64 0)) (lte (var i) (var n)))
                (decreases (sub (var n) (var i)))
                (body
                  (let ms (mut_slice u8) (buf_as_mut_slice b))
                  (slice_set ms (var i) (cast u8 (i32 7)))
                  (set i (add (var i) (i64 1)))))
              (slice_set out (i64 0) (slice_index (buf_as_slice b) (i64 0)))
              (ret))))"""),

        # 5. deref_set into (mut_ref (stack_buf u8 4)) param followed by mutating tmp cannot prove (*r)[0] == 42
        ("g12_neg_deref_set_copy", """(module "m" (ir_version 10)
          (fn "fn:f" (name "f") (vis public) (params (r (mut_ref (stack_buf u8 4))) (out (mut_slice u8))) (ret void)
            (requires (gte (slice_len (var out)) (i64 1)))
            (ensures (eq (slice_index (var out) (i64 0)) (cast u8 (i32 42))))
            (effects read_mem write_mem)
            (body
              (let tmp (stack_buf u8 4) (stack_buf_zero u8 4))
              (deref_set r (var tmp))
              (slice_set tmp (i64 0) (cast u8 (i32 42)))
              (let cp (stack_buf u8 4) (deref (var r)))
              (slice_set out (i64 0) (slice_index (buf_as_slice cp) (i64 0)))
              (ret))))"""),

        # 6. Loop (set s (subslice (var s) 1 ...)) cannot prove s[0] == a[0]
        ("g12_neg_loop_subslice_rebind", """(module "m" (ir_version 10)
          (fn "fn:f" (name "f") (vis public) (params (a (slice u8)) (k i64)) (ret u8)
            (requires (gte (slice_len (var a)) (i64 4)) (gte (var k) (i64 0)) (lte (var k) (i64 2)))
            (ensures (eq (var result) (slice_index (var a) (i64 0))))
            (effects read_mem)
            (body
              (let s (slice u8) (var a))
              (let i i64 (i64 0))
              (while (lt (var i) (var k))
                (invariant (gte (var i) (i64 0)) (lte (var i) (var k)) (gte (slice_len (var s)) (sub (i64 4) (var i))))
                (decreases (sub (var k) (var i)))
                (body
                  (set s (subslice (var s) (i64 1) (sub (slice_len (var s)) (i64 1))))
                  (set i (add (var i) (i64 1)))))
              (ret (slice_index (var s) (i64 0))))))"""),

        # 7. old(field (var c) n) after field_set cannot prove c.n == old(c.n)
        ("g12_neg_old_field", """(module "m" (ir_version 10)
          (struct "Cnt" (vis public) (field n i64))
          (fn "fn:f" (name "f") (vis public) (params (c (mut_ref (struct "Cnt")))) (ret void)
            (requires (gte (field (deref (var c)) n) (i64 0)) (lte (field (deref (var c)) n) (i64 100)))
            (ensures (eq (field (deref (var c)) n) (old (field (deref (var c)) n))))
            (effects read_mem write_mem)
            (body
              (field_set c n (add (field (deref (var c)) n) (i64 1)))
              (ret))))"""),

        # 8. Extern FFI call passing (slice_as_raw_ptr (var s)) on mut_slice cannot prove s[0] == old(s[0])
        ("g12_neg_ffi_raw_ptr", """(module "m" (ir_version 10)
          (extern "ext:c_clobber" (c_name "c_clobber") (params (p (handle "RawBuf"))) (ret void) (effects ffi write_mem))
          (fn "fn:f" (name "f") (vis public) (params (s (mut_slice u8))) (ret void)
            (requires (gte (slice_len (var s)) (i64 1)))
            (ensures (eq (slice_index (var s) (i64 0)) (old (slice_index (var s) (i64 0)))))
            (effects ffi read_mem write_mem)
            (body
              (expr (call "ext:c_clobber" (slice_as_raw_ptr (var s))))
              (ret))))"""),
    ]
    for name, src in g12_neg_cases:
        assert_fail_stage(d, name, src, "vc", code="contract")

    # =========================================================================
    # G1.3: Quantified AUFBV + old(...) End-to-End Proof Showcases (HIPAA & Morphe)
    # =========================================================================

    # 1. HIPAA csv_find_token (positive)
    src_csv_ok = """(module "hipaa_csv" (ir_version 10)
      (fn "fn:csv_find_token" (name "csv_find_token") (vis public)
        (params (hay (slice u8)) (tok (slice u8))) (ret i64)
        (requires (gt (slice_len (var tok)) (i64 0)))
        (ensures
          (gte (var result) (i64 -1))
          (or (lt (var result) (i64 0))
              (and (lte (add (var result) (slice_len (var tok))) (slice_len (var hay)))
                   (and (or (eq (var result) (i64 0))
                            (eq (slice_index (var hay) (sub (var result) (i64 1))) (cast u8 (i32 44))))
                        (and (or (eq (add (var result) (slice_len (var tok))) (slice_len (var hay)))
                                 (eq (slice_index (var hay) (add (var result) (slice_len (var tok)))) (cast u8 (i32 44))))
                             (forall (j i64) (range (i64 0) (slice_len (var tok)))
                               (eq (slice_index (var hay) (add (var result) (var j)))
                                   (slice_index (var tok) (var j)))))))))
        (effects read_mem)
        (body
          (let hlen i64 (slice_len (var hay)))
          (let tlen i64 (slice_len (var tok)))
          (if (gt (var tlen) (var hlen)) (then (ret (i64 -1))))
          (let limit i64 (sub (var hlen) (var tlen)))
          (let pos i64 (i64 0))
          (while (lte (var pos) (var limit))
            (invariant (gte (var pos) (i64 0)) (lte (var pos) (add (var limit) (i64 1))))
            (decreases (sub (add (var limit) (i64 1)) (var pos)))
            (body
              (let left_ok bool (or (eq (var pos) (i64 0))
                                    (eq (slice_index (var hay) (sub (var pos) (i64 1))) (cast u8 (i32 44)))))
              (let right_ok bool (or (eq (add (var pos) (var tlen)) (var hlen))
                                     (eq (slice_index (var hay) (add (var pos) (var tlen))) (cast u8 (i32 44)))))
              (if (and (var left_ok) (var right_ok))
                (then
                  (let j i64 (i64 0))
                  (let matched bool (bool true))
                  (while (and (lt (var j) (var tlen)) (var matched))
                    (invariant
                      (gte (var j) (i64 0))
                      (lte (var j) (var tlen))
                      (or (not (var matched))
                          (forall (k i64) (range (i64 0) (var j))
                            (eq (slice_index (var hay) (add (var pos) (var k)))
                                (slice_index (var tok) (var k))))))
                    (decreases (sub (var tlen) (var j)))
                    (body
                      (if (neq (slice_index (var hay) (add (var pos) (var j))) (slice_index (var tok) (var j)))
                        (then (set matched (bool false))))
                      (set j (add (var j) (i64 1)))))
                  (if (var matched) (then (ret (var pos))))))
              (set pos (add (var pos) (i64 1)))))
          (ret (i64 -1)))))"""
    assert_ok(d, "g13_csv_ok", src_csv_ok)

    # 2. HIPAA csv_find_token broken (negative: removing left-boundary comma check caught by Z3)
    src_csv_bad = src_csv_ok.replace(
        """(let left_ok bool (or (eq (var pos) (i64 0))
                                    (eq (slice_index (var hay) (sub (var pos) (i64 1))) (cast u8 (i32 44)))))""",
        "(let left_ok bool (bool true))"
    )
    assert src_csv_bad != src_csv_ok
    assert_fail_stage(d, "g13_csv_bad_spoof", src_csv_bad, "vc", code="contract")

    # 3. HIPAA redact_range (positive)
    src_redact_ok = """(module "hipaa_redact" (ir_version 10)
      (fn "fn:redact_range" (name "redact_range") (vis public)
        (params (buf (mut_slice u8)) (off i64) (n i64)) (ret void)
        (requires
          (gte (var off) (i64 0)) (gte (var n) (i64 0))
          (lte (var off) (slice_len (var buf)))
          (lte (var n) (sub (slice_len (var buf)) (var off))))
        (ensures
          (forall (i i64) (range (var off) (add (var off) (var n)))
            (eq (slice_index (var buf) (var i)) (cast u8 (i32 0))))
          (forall (i i64) (range (i64 0) (var off))
            (eq (slice_index (var buf) (var i)) (old (slice_index (var buf) (var i)))))
          (forall (i i64) (range (add (var off) (var n)) (slice_len (var buf)))
            (eq (slice_index (var buf) (var i)) (old (slice_index (var buf) (var i))))))
        (effects read_mem write_mem)
        (body
          (let end i64 (add (var off) (var n)))
          (let i i64 (var off))
          (while (lt (var i) (var end))
            (invariant
              (gte (var i) (var off))
              (lte (var i) (var end))
              (forall (k i64) (range (var off) (var i))
                (eq (slice_index (var buf) (var k)) (cast u8 (i32 0))))
              (forall (k i64) (range (i64 0) (var off))
                (eq (slice_index (var buf) (var k)) (old (slice_index (var buf) (var k)))))
              (forall (k i64) (range (var i) (slice_len (var buf)))
                (eq (slice_index (var buf) (var k)) (old (slice_index (var buf) (var k))))))
            (decreases (sub (var end) (var i)))
            (body
              (slice_set buf (var i) (cast u8 (i32 0)))
              (set i (add (var i) (i64 1)))))
          (ret))))"""
    assert_ok(d, "g13_redact_ok", src_redact_ok)

    # 4. HIPAA redact_range off-by-one (negative: stopping at off + n - 1 rejected by Z3)
    src_redact_bad = """(module "hipaa_redact_bad" (ir_version 10)
      (fn "fn:redact_range_bad" (name "redact_range_bad") (vis public)
        (params (buf (mut_slice u8)) (off i64) (n i64)) (ret void)
        (requires
          (gte (var off) (i64 0)) (gt (var n) (i64 0))
          (lte (var off) (slice_len (var buf)))
          (lte (var n) (sub (slice_len (var buf)) (var off))))
        (ensures
          (forall (i i64) (range (var off) (add (var off) (var n)))
            (eq (slice_index (var buf) (var i)) (cast u8 (i32 0)))))
        (effects read_mem write_mem)
        (body
          (let end i64 (sub (add (var off) (var n)) (i64 1)))
          (let i i64 (var off))
          (while (lt (var i) (var end))
            (invariant
              (gte (var i) (var off))
              (lte (var i) (var end))
              (forall (k i64) (range (var off) (var i))
                (eq (slice_index (var buf) (var k)) (cast u8 (i32 0)))))
            (decreases (sub (var end) (var i)))
            (body
              (slice_set buf (var i) (cast u8 (i32 0)))
              (set i (add (var i) (i64 1)))))
          (ret))))"""
    assert_fail_stage(d, "g13_redact_off_by_one", src_redact_bad, "vc", code="contract")

    # 5. Interprocedural mut_slice call (redact_two positive + opaque-callee negative)
    src_redact_two_ok = """(module "hipaa_redact_two" (ir_version 10)
      (fn "fn:redact_range" (name "redact_range") (vis private)
        (params (buf (mut_slice u8)) (off i64) (n i64)) (ret void)
        (requires
          (gte (var off) (i64 0)) (gte (var n) (i64 0))
          (lte (var off) (slice_len (var buf)))
          (lte (var n) (sub (slice_len (var buf)) (var off))))
        (ensures
          (forall (i i64) (range (var off) (add (var off) (var n)))
            (eq (slice_index (var buf) (var i)) (cast u8 (i32 0))))
          (forall (i i64) (range (i64 0) (var off))
            (eq (slice_index (var buf) (var i)) (old (slice_index (var buf) (var i)))))
          (forall (i i64) (range (add (var off) (var n)) (slice_len (var buf)))
            (eq (slice_index (var buf) (var i)) (old (slice_index (var buf) (var i))))))
        (effects read_mem write_mem)
        (body
          (let end i64 (add (var off) (var n)))
          (let i i64 (var off))
          (while (lt (var i) (var end))
            (invariant
              (gte (var i) (var off))
              (lte (var i) (var end))
              (forall (k i64) (range (var off) (var i))
                (eq (slice_index (var buf) (var k)) (cast u8 (i32 0))))
              (forall (k i64) (range (i64 0) (var off))
                (eq (slice_index (var buf) (var k)) (old (slice_index (var buf) (var k)))))
              (forall (k i64) (range (var i) (slice_len (var buf)))
                (eq (slice_index (var buf) (var k)) (old (slice_index (var buf) (var k))))))
            (decreases (sub (var end) (var i)))
            (body
              (slice_set buf (var i) (cast u8 (i32 0)))
              (set i (add (var i) (i64 1)))))
          (ret)))
      (fn "fn:redact_two" (name "redact_two") (vis public)
        (params (buf (mut_slice u8)) (n1 i64) (n2 i64)) (ret void)
        (requires
          (gte (var n1) (i64 0)) (gte (var n2) (i64 0))
          (lte (var n1) (slice_len (var buf)))
          (lte (var n2) (sub (slice_len (var buf)) (var n1))))
        (ensures
          (forall (i i64) (range (i64 0) (add (var n1) (var n2)))
            (eq (slice_index (var buf) (var i)) (cast u8 (i32 0))))
          (forall (i i64) (range (add (var n1) (var n2)) (slice_len (var buf)))
            (eq (slice_index (var buf) (var i)) (old (slice_index (var buf) (var i))))))
        (effects read_mem write_mem)
        (body
          (expr (call "fn:redact_range" (var buf) (i64 0) (var n1)))
          (expr (call "fn:redact_range" (var buf) (var n1) (var n2)))
          (ret))))"""
    assert_ok(d, "g13_redact_two_ok", src_redact_two_ok)

    src_opaque_callee_bad = """(module "opaque_mut" (ir_version 10)
      (fn "fn:opaque_touch" (name "opaque_touch") (vis private)
        (params (buf (mut_slice u8))) (ret void)
        (requires (gte (slice_len (var buf)) (i64 1)))
        (effects read_mem write_mem)
        (body
          (slice_set buf (i64 0) (cast u8 (i32 1)))
          (ret)))
      (fn "fn:caller_bad" (name "caller_bad") (vis public)
        (params (buf (mut_slice u8))) (ret void)
        (requires (gte (slice_len (var buf)) (i64 2)))
        (ensures (eq (slice_index (var buf) (i64 1)) (old (slice_index (var buf) (i64 1)))))
        (effects read_mem write_mem)
        (body
          (expr (call "fn:opaque_touch" (var buf)))
          (ret))))"""
    assert_fail_stage(d, "g13_opaque_callee_bad", src_opaque_callee_bad, "vc", code="contract")

    # 6. Morphe write_morphe_header (positive + wrong-magic negative)
    src_morphe_ok = """(module "morphe_hdr" (ir_version 10)
      (fn "fn:write_morphe_header" (name "write_morphe_header") (vis public)
        (params (out (mut_slice u8)) (version u32) (flags u16)) (ret void)
        (requires (gte (slice_len (var out)) (i64 10)))
        (ensures
          (eq (slice_index (var out) (i64 0)) (cast u8 (i32 77)))
          (eq (slice_index (var out) (i64 1)) (cast u8 (i32 82)))
          (eq (slice_index (var out) (i64 2)) (cast u8 (i32 80)))
          (eq (slice_index (var out) (i64 3)) (cast u8 (i32 72)))
          (eq (slice_load_u32_le (var out) (i64 4)) (var version))
          (eq (slice_load_u16_le (var out) (i64 8)) (cast u32 (var flags)))
          (forall (i i64) (range (i64 10) (slice_len (var out)))
            (eq (slice_index (var out) (var i)) (old (slice_index (var out) (var i))))))
        (effects read_mem write_mem)
        (body
          (let magic (slice u8) (strz_as_slice (str_z "MRPH")))
          (slice_copy (var out) (i64 0) (var magic) (i64 0) (i64 4))
          (slice_store_u32_le out (i64 4) (var version))
          (slice_store_u16_le out (i64 8) (var flags))
          (ret))))"""
    assert_ok(d, "g13_morphe_hdr_ok", src_morphe_ok)

    src_morphe_bad = src_morphe_ok.replace('(str_z "MRPH")', '(str_z "MRPX")')
    assert src_morphe_bad != src_morphe_ok
    assert_fail_stage(d, "g13_morphe_hdr_bad_magic", src_morphe_bad, "vc", code="contract")

    # 7. slice_copy (symbolic length: positive + off-by-one negative)
    src_scopy_ok = """(module "scopy_sym" (ir_version 10)
      (fn "fn:copy_range" (name "copy_range") (vis public)
        (params (dst (mut_slice u8)) (doff i64) (src (slice u8)) (soff i64) (n i64)) (ret void)
        (requires
          (gte (var doff) (i64 0)) (gte (var soff) (i64 0)) (gte (var n) (i64 0))
          (lte (var doff) (slice_len (var dst)))
          (lte (var n) (sub (slice_len (var dst)) (var doff)))
          (lte (var soff) (slice_len (var src)))
          (lte (var n) (sub (slice_len (var src)) (var soff))))
        (ensures
          (forall (i i64) (range (i64 0) (var n))
            (eq (slice_index (var dst) (add (var doff) (var i)))
                (slice_index (var src) (add (var soff) (var i)))))
          (forall (i i64) (range (i64 0) (var doff))
            (eq (slice_index (var dst) (var i)) (old (slice_index (var dst) (var i)))))
          (forall (i i64) (range (add (var doff) (var n)) (slice_len (var dst)))
            (eq (slice_index (var dst) (var i)) (old (slice_index (var dst) (var i))))))
        (effects read_mem write_mem)
        (body
          (slice_copy (var dst) (var doff) (var src) (var soff) (var n))
          (ret))))"""
    assert_ok(d, "g13_scopy_ok", src_scopy_ok)

    src_scopy_bad = """(module "scopy_sym_bad" (ir_version 10)
      (fn "fn:copy_range_bad" (name "copy_range_bad") (vis public)
        (params (dst (mut_slice u8)) (doff i64) (src (slice u8)) (soff i64) (n i64)) (ret void)
        (requires
          (gte (var doff) (i64 0)) (gte (var soff) (i64 0)) (gte (var n) (i64 0))
          (lt (var doff) (slice_len (var dst)))
          (lt (var n) (sub (slice_len (var dst)) (var doff)))
          (lt (var soff) (slice_len (var src)))
          (lt (var n) (sub (slice_len (var src)) (var soff))))
        (ensures
          (forall (i i64) (range (i64 0) (add (var n) (i64 1)))
            (eq (slice_index (var dst) (add (var doff) (var i)))
                (slice_index (var src) (add (var soff) (var i))))))
        (effects read_mem write_mem)
        (body
          (slice_copy (var dst) (var doff) (var src) (var soff) (var n))
          (ret))))"""
    assert_fail_stage(d, "g13_scopy_off_by_one", src_scopy_bad, "vc", code="contract")

print("OK: Track G1 SMT Arrays (QF_ABV/AUFBV), forall/old, soundness guards & HIPAA/Morphe proof showcases passed")
PY

echo "=== [G2] FFI & Typed Callback Boundary Contracts, Consistency Guard, Behavioral Subtyping & TCB Auditing ==="
python3 - "${OUT_DIR}/telos_stage3" <<'PY'
import json, os, subprocess, sys, tempfile

TELOS = sys.argv[1]

def write_mod(d, name, src, ext="telos"):
    p = os.path.join(d, f"{name}.{ext}")
    with open(p, "w") as f:
        f.write(src)
    return p

def run_verify(d, name, src, timeout=30, ext="telos"):
    p = write_mod(d, name, src, ext=ext)
    r = subprocess.run([TELOS, "verify", "--input", p, "--no-cache", "--json"],
                       capture_output=True, text=True, timeout=timeout)
    try:
        data = json.loads(r.stdout) if r.stdout.strip().startswith("{") else {}
    except json.JSONDecodeError:
        data = {}
    return r, data

def assert_ok(d, name, src, timeout=30):
    r, data = run_verify(d, name, src, timeout=timeout)
    assert r.returncode == 0 and data.get("ok") is True, (
        f"[{name}] expected ok=True, rc={r.returncode}\nstdout={r.stdout}\nstderr={r.stderr}"
    )
    return data

def assert_fail_stage(d, name, src, stage, code=None, timeout=30, ext="telos"):
    r, data = run_verify(d, name, src, timeout=timeout, ext=ext)
    diags = data.get("diagnostics", [])
    ok_stage = any(
        dg.get("stage") == stage and (code is None or dg.get("code") == code)
        for dg in diags
    )
    assert r.returncode > 0 and data.get("ok") is False and ok_stage, (
        f"[{name}] expected fail stage={stage} code={code}, rc={r.returncode}, diags={diags}\n"
        f"stdout={r.stdout}\nstderr={r.stderr}"
    )
    return data

with tempfile.TemporaryDirectory(dir="/tmp", prefix="t_g2_") as d:
    # =========================================================================
    # G2.1: Syntax, Lossless S-expr/JSON Round-Trip & Typechecker Rejections
    # =========================================================================
    src_g21_rt = """(module "g21_rt" (ir_version 10)
      (extern "ext:redact_c" (c_name "redact_c")
        (params (buf (mut_slice u8)) (off i64) (n i64)) (ret void)
        (requires
          (gte (var off) (i64 0))
          (gte (var n) (i64 0))
          (lte (var off) (slice_len (var buf)))
          (lte (var n) (sub (slice_len (var buf)) (var off))))
        (ensures
          (forall (i i64) (range (var off) (add (var off) (var n)))
            (eq (slice_index (var buf) (var i)) (cast u8 (i32 0))))
          (forall (i i64) (range (i64 0) (var off))
            (eq (slice_index (var buf) (var i)) (old (slice_index (var buf) (var i)))))
          (forall (i i64) (range (add (var off) (var n)) (slice_len (var buf)))
            (eq (slice_index (var buf) (var i)) (old (slice_index (var buf) (var i))))))
        (effects ffi read_mem write_mem))

      (extern "ext:empty_c" (c_name "empty_c")
        (params (x i64)) (ret i64)
        (requires)
        (ensures)
        (effects ffi))

      (fn "fn:rt_holder" (name "rt_holder") (vis public)
        (params
          (cb (fn_ptr
            (params (buf (mut_slice u8)) (n i64))
            (ret i64)
            (effects read_mem write_mem)
            (requires (gte (var n) (i64 0)) (lte (var n) (slice_len (var buf))))
            (ensures
              (eq (var result) (var n))
              (forall (i i64) (range (i64 0) (var n))
                (eq (slice_index (var buf) (var i)) (cast u8 (i32 0)))))))
          (mix (fn_ptr
            (params (x i64) i64)
            (ret i64)
            (effects)
            (requires (gt (var x) (i64 0)))
            (ensures (gte (var result) (var x)))))
          (leg (fn_ptr (params i64 u8) (ret i64) (effects)))
          (emp (fn_ptr (params (z i64)) (ret i64) (effects) (requires) (ensures))))
        (ret i64)
        (effects)
        (body (ret (i64 0)))))"""

    # 1. 2-pass canonical idempotency: sexpr -> json1 -> sexpr1 -> json2 -> sexpr2
    p_rt = write_mod(d, "g21_rt", src_g21_rt)
    r_j1 = subprocess.run([TELOS, "fmt", "--input", p_rt, "--to", "json"], capture_output=True, text=True, timeout=30)
    assert r_j1.returncode == 0, f"g21 fmt --to json (1) failed: {r_j1.stderr}"
    try:
        j1_obj = json.loads(r_j1.stdout)
    except json.JSONDecodeError as exc:
        raise AssertionError(f"g21 fmt --to json (1) invalid JSON: {exc}\n{r_j1.stdout}")
    assert j1_obj.get("module_name") == "g21_rt", j1_obj
    p_j1 = write_mod(d, "g21_rt_1", r_j1.stdout, ext="json")

    r_sx1 = subprocess.run([TELOS, "fmt", "--input", p_j1, "--to", "sexpr"], capture_output=True, text=True, timeout=30)
    assert r_sx1.returncode == 0, f"g21 fmt --to sexpr (1) failed: {r_sx1.stderr}"
    sx1 = r_sx1.stdout
    assert "(forall (" in sx1 and "(old (slice_index" in sx1, sx1
    assert "(params (x i64) i64)" in sx1, sx1
    assert "(params i64 u8)" in sx1, sx1
    assert "(requires)" not in sx1 and "(ensures)" not in sx1, f"empty requires/ensures not normalized:\n{sx1}"
    p_sx1 = write_mod(d, "g21_rt_1", sx1)

    r_j2 = subprocess.run([TELOS, "fmt", "--input", p_sx1, "--to", "json"], capture_output=True, text=True, timeout=30)
    assert r_j2.returncode == 0, f"g21 fmt --to json (2) failed: {r_j2.stderr}"
    assert r_j1.stdout == r_j2.stdout, "g21 fmt json->sexpr->json canonical mismatch"
    p_j2 = write_mod(d, "g21_rt_2", r_j2.stdout, ext="json")

    r_sx2 = subprocess.run([TELOS, "fmt", "--input", p_j2, "--to", "sexpr"], capture_output=True, text=True, timeout=30)
    assert r_sx2.returncode == 0, f"g21 fmt --to sexpr (2) failed: {r_sx2.stderr}"
    assert sx1 == r_sx2.stdout, "g21 fmt sexpr->json->sexpr canonical mismatch"
    assert_ok(d, "g21_rt_verify", sx1)

    # 2. Malformed parse rejections (stage="parse", code="parse_err")
    for bad_name, bad_src in [
        ("g21_dup_req", """(module "m" (ir_version 10)
          (fn "fn:f" (name "f") (vis public)
            (params (cb (fn_ptr (params (x i64)) (ret i64) (effects)
              (requires (gt (var x) (i64 0)))
              (requires (lt (var x) (i64 10))))))
            (ret i64) (effects) (body (ret (i64 0)))))"""),
        ("g21_dup_params", """(module "m" (ir_version 10)
          (fn "fn:f" (name "f") (vis public)
            (params (cb (fn_ptr (params i64) (params i64) (ret i64) (effects))))
            (ret i64) (effects) (body (ret (i64 0)))))"""),
    ]:
        pb = write_mod(d, bad_name, bad_src)
        rb = subprocess.run([TELOS, "fmt", "--input", pb, "--to", "json"], capture_output=True, text=True, timeout=30)
        assert rb.returncode > 0 and rb.stderr.strip(), (
            f"[{bad_name}] expected fmt parse error, rc={rb.returncode}, stderr={rb.stderr!r}"
        )
        assert_fail_stage(d, bad_name + "_verify", bad_src, "parse", code="parse_err")

    # JSON "param_names": ["ref"] keyword rejection
    src_json_seed = """(module "g21_jkw" (ir_version 10)
      (fn "fn:f" (name "f") (vis public)
        (params (cb (fn_ptr (params (x i64)) (ret i64) (effects))))
        (ret i64) (effects) (body (ret (i64 0)))))"""
    p_jseed = write_mod(d, "g21_jseed", src_json_seed)
    r_jseed = subprocess.run([TELOS, "fmt", "--input", p_jseed, "--to", "json"], capture_output=True, text=True, timeout=30)
    assert r_jseed.returncode == 0, r_jseed.stderr
    assert '"param_names":["x"]' in r_jseed.stdout, r_jseed.stdout
    bad_json_kw = r_jseed.stdout.replace('"param_names":["x"]', '"param_names":["ref"]', 1)
    assert bad_json_kw != r_jseed.stdout
    p_bad_json = write_mod(d, "g21_json_kw_fmt", bad_json_kw, ext="json")
    r_bjs = subprocess.run([TELOS, "fmt", "--input", p_bad_json, "--to", "sexpr"], capture_output=True, text=True, timeout=30)
    assert r_bjs.returncode > 0 and r_bjs.stderr.strip(), (
        f"[g21_json_kw] expected fmt parse error, rc={r_bjs.returncode}, stderr={r_bjs.stderr!r}"
    )
    assert_fail_stage(d, "g21_json_kw_verify", bad_json_kw, "parse", code="parse_err", ext="json")

    # 3. 6 negative typechecker rejections
    g21_tc_cases = [
        ("g21_tc_ext_res_in_req", "type_mismatch", """(module "m" (ir_version 10)
          (extern "ext:e" (c_name "e") (params (x i64)) (ret i64)
            (requires (gt (var result) (i64 0))) (effects ffi)))"""),
        ("g21_tc_ext_old_in_req", "type_mismatch", """(module "m" (ir_version 10)
          (extern "ext:e" (c_name "e") (params (x i64)) (ret i64)
            (requires (eq (old (var x)) (i64 0))) (effects ffi)))"""),
        ("g21_tc_ext_old_res_in_ens", "type_mismatch", """(module "m" (ir_version 10)
          (extern "ext:e" (c_name "e") (params (x i64)) (ret i64)
            (ensures (eq (var result) (old (var result)))) (effects ffi)))"""),
        ("g21_tc_fp_old_in_req", "type_mismatch", """(module "m" (ir_version 10)
          (fn "fn:f" (name "f") (vis public)
            (params (cb (fn_ptr (params (x i64)) (ret i64) (effects)
              (requires (eq (old (var x)) (i64 0))))))
            (ret i64) (effects) (body (ret (i64 0)))))"""),
        ("g21_tc_fp_nonbool_ens", "type_mismatch", """(module "m" (ir_version 10)
          (fn "fn:f" (name "f") (vis public)
            (params (cb (fn_ptr (params (x i64)) (ret i64) (effects)
              (ensures (var x)))))
            (ret i64) (effects) (body (ret (i64 0)))))"""),
        ("g21_tc_ext_eff_in_req", "effect", """(module "m" (ir_version 10)
          (extern "ext:e" (c_name "e") (params (x i64)) (ret i64)
            (requires (gte (clock_monotonic_ns) (i64 0))) (effects io ffi)))"""),
    ]
    for name, exp_code, src in g21_tc_cases:
        assert_fail_stage(d, name, src, "type", code=exp_code)

    # =========================================================================
    # G2.2: extern Boundary Contracts & Consistency Guard
    # =========================================================================
    src_g22_pos = """(module "g22_hipaa_ffi" (ir_version 10)
      (extern "ext:redact_c" (c_name "redact_c")
        (params (buf (mut_slice u8)) (off i64) (n i64)) (ret void)
        (requires
          (gte (var off) (i64 0)) (gte (var n) (i64 0))
          (lte (var off) (slice_len (var buf)))
          (lte (var n) (sub (slice_len (var buf)) (var off))))
        (ensures
          (forall (i i64) (range (var off) (add (var off) (var n)))
            (eq (slice_index (var buf) (var i)) (cast u8 (i32 0))))
          (forall (i i64) (range (i64 0) (var off))
            (eq (slice_index (var buf) (var i)) (old (slice_index (var buf) (var i)))))
          (forall (i i64) (range (add (var off) (var n)) (slice_len (var buf)))
            (eq (slice_index (var buf) (var i)) (old (slice_index (var buf) (var i))))))
        (effects ffi read_mem write_mem))

      (fn "fn:redact_two_ffi" (name "redact_two_ffi") (vis public)
        (params (buf (mut_slice u8)) (n1 i64) (n2 i64)) (ret void)
        (requires
          (gte (var n1) (i64 0)) (gte (var n2) (i64 0))
          (lte (var n1) (slice_len (var buf)))
          (lte (var n2) (sub (slice_len (var buf)) (var n1))))
        (ensures
          (forall (i i64) (range (i64 0) (add (var n1) (var n2)))
            (eq (slice_index (var buf) (var i)) (cast u8 (i32 0))))
          (forall (i i64) (range (add (var n1) (var n2)) (slice_len (var buf)))
            (eq (slice_index (var buf) (var i)) (old (slice_index (var buf) (var i))))))
        (effects ffi read_mem write_mem)
        (body
          (expr (call "ext:redact_c" (var buf) (i64 0) (var n1)))
          (expr (call "ext:redact_c" (var buf) (var n1) (var n2)))
          (ret))))"""
    assert_ok(d, "g22_hipaa_ffi_ok", src_g22_pos)

    src_g22_drop_tail = src_g22_pos.replace(
        """          (forall (i i64) (range (add (var off) (var n)) (slice_len (var buf)))
            (eq (slice_index (var buf) (var i)) (old (slice_index (var buf) (var i))))))""",
        ")",
        1,
    )
    assert src_g22_drop_tail != src_g22_pos

    g22_neg_cases = [
        # 1. Caller violates extern requires
        ("g22_neg_req_viol", """(module "m" (ir_version 10)
          (extern "ext:pos_c" (c_name "pos_c") (params (x i64)) (ret i64)
            (requires (gt (var x) (i64 0)))
            (ensures (gte (var result) (i64 0)))
            (effects ffi))
          (fn "fn:caller" (name "caller") (vis public) (params (x i64)) (ret i64) (effects ffi)
            (body (ret (call "ext:pos_c" (var x))))))"""),

        # 2. Contradictory extern ensures (never called) rejected by consistency guard
        ("g22_neg_contradict_ens", """(module "m" (ir_version 10)
          (extern "ext:bogus" (c_name "bogus") (params (x i64)) (ret i64)
            (ensures (gt (var result) (i64 10)) (lt (var result) (i64 5)))
            (effects ffi)))"""),

        # 3. Contradictory extern calling pure Telos helper fn:first_byte(buf) whose ensures uses slice_index
        ("g22_neg_helper_slice_contradict", """(module "m" (ir_version 10)
          (fn "fn:first_byte" (name "first_byte") (vis public)
            (params (buf (slice u8))) (ret u8)
            (requires (gte (slice_len (var buf)) (i64 1)))
            (ensures (eq (var result) (slice_index (var buf) (i64 0))))
            (effects read_mem)
            (body (ret (slice_index (var buf) (i64 0)))))
          (extern "ext:bad_hdr" (c_name "bad_hdr")
            (params (buf (slice u8))) (ret i64)
            (requires
              (gte (slice_len (var buf)) (i64 1))
              (eq (call "fn:first_byte" (var buf)) (cast u8 (i32 1))))
            (ensures
              (eq (call "fn:first_byte" (var buf)) (cast u8 (i32 2))))
            (effects ffi read_mem)))"""),

        # 4. Unsatisfiable requires-only extern rejected
        ("g22_neg_unsat_req_only", """(module "m" (ir_version 10)
          (extern "ext:imposs_req" (c_name "imposs_req") (params (x i64)) (ret void)
            (requires (gt (var x) (i64 10)) (lt (var x) (i64 5)))
            (effects ffi)))"""),

        # 5. Contradictory void-return extern ensures (0 == 1) rejected by consistency guard
        ("g22_neg_void_false_ens", """(module "m" (ir_version 10)
          (extern "ext:void_false" (c_name "void_false") (params (x i64)) (ret void)
            (ensures (eq (i32 0) (i32 1)))
            (effects ffi)))"""),

        # 6. HIPAA FFI negative counterpart: dropping ext:redact_c tail old(...) frame breaks caller framing
        ("g22_neg_hipaa_drop_tail_frame", src_g22_drop_tail),
    ]
    for name, src in g22_neg_cases:
        assert_fail_stage(d, name, src, "vc", code="contract")

    # =========================================================================
    # G2.3: fn_ptr Callback Contracts, Behavioral Subtyping & Termination Soundness
    # =========================================================================
    src_g23_pos = """(module "g23_cb_pos" (ir_version 10)
      ;; Alpha-renamed C-FFI extern for array/slice forall+old behavioral subtyping (uses_arr == 1)
      (extern "ext:redact_c" (c_name "redact_c")
        (params (dst (mut_slice u8)) (start i64) (cnt i64)) (ret void)
        (requires
          (gte (var start) (i64 0)) (gte (var cnt) (i64 0))
          (lte (var start) (slice_len (var dst)))
          (lte (var cnt) (sub (slice_len (var dst)) (var start))))
        (ensures
          (forall (i i64) (range (var start) (add (var start) (var cnt)))
            (eq (slice_index (var dst) (var i)) (cast u8 (i32 0))))
          (forall (i i64) (range (i64 0) (var start))
            (eq (slice_index (var dst) (var i)) (old (slice_index (var dst) (var i)))))
          (forall (i i64) (range (add (var start) (var cnt)) (slice_len (var dst)))
            (eq (slice_index (var dst) (var i)) (old (slice_index (var dst) (var i))))))
        (effects ffi read_mem write_mem))

      ;; Dendron-style value_op_cb with non-null guard
      (fn "fn:apply_value_op" (name "apply_value_op") (vis public)
        (params
          (cb (fn_ptr
            (params (v i64)) (ret i64) (effects)
            (requires (gte (var v) (i64 0)) (lte (var v) (i64 1000)))
            (ensures (gte (var result) (var v)) (lte (var result) (add (var v) (i64 10))))))
          (x i64))
        (ret i64)
        (requires (not (fn_ptr_is_null (var cb))) (gte (var x) (i64 0)) (lte (var x) (i64 1000)))
        (ensures (gte (var result) (var x)) (lte (var result) (add (var x) (i64 10))))
        (effects)
        (body (ret (call_indirect (var cb) (var x)))))

      ;; Stronger implementation: weaker requires, stronger ensures, different param name
      (fn "fn:strong_inc" (name "strong_inc") (vis public)
        (params (input i64)) (ret i64)
        (requires (gte (var input) (i64 -100)) (lte (var input) (i64 10000)))
        (ensures (eq (var result) (add (var input) (i64 1))))
        (effects)
        (body (ret (add (var input) (i64 1)))))

      (fn "fn:pass_strong" (name "pass_strong") (vis public)
        (params (x i64)) (ret i64)
        (requires (gte (var x) (i64 0)) (lte (var x) (i64 1000)))
        (ensures (gte (var result) (var x)) (lte (var result) (add (var x) (i64 10))))
        (effects)
        (body (ret (call "fn:apply_value_op" (fn_addr "fn:strong_inc") (var x)))))

      ;; HIPAA byte-redaction callback with non-null guard proving caller buffer framing
      (fn "fn:redact_via_cb" (name "redact_via_cb") (vis public)
        (params
          (buf (mut_slice u8)) (off i64) (n i64)
          (redact_cb (fn_ptr
            (params (b (mut_slice u8)) (s i64) (len i64)) (ret void)
            (effects ffi read_mem write_mem)
            (requires
              (gte (var s) (i64 0)) (gte (var len) (i64 0))
              (lte (var s) (slice_len (var b)))
              (lte (var len) (sub (slice_len (var b)) (var s))))
            (ensures
              (forall (i i64) (range (var s) (add (var s) (var len)))
                (eq (slice_index (var b) (var i)) (cast u8 (i32 0))))
              (forall (i i64) (range (i64 0) (var s))
                (eq (slice_index (var b) (var i)) (old (slice_index (var b) (var i)))))
              (forall (i i64) (range (add (var s) (var len)) (slice_len (var b)))
                (eq (slice_index (var b) (var i)) (old (slice_index (var b) (var i)))))))))
        (ret void)
        (requires
          (not (fn_ptr_is_null (var redact_cb)))
          (gte (var off) (i64 0)) (gte (var n) (i64 0))
          (lte (var off) (slice_len (var buf)))
          (lte (var n) (sub (slice_len (var buf)) (var off))))
        (ensures
          (forall (i i64) (range (var off) (add (var off) (var n)))
            (eq (slice_index (var buf) (var i)) (cast u8 (i32 0))))
          (forall (i i64) (range (i64 0) (var off))
            (eq (slice_index (var buf) (var i)) (old (slice_index (var buf) (var i)))))
          (forall (i i64) (range (add (var off) (var n)) (slice_len (var buf)))
            (eq (slice_index (var buf) (var i)) (old (slice_index (var buf) (var i))))))
        (effects ffi read_mem write_mem)
        (body
          (expr (call_indirect (var redact_cb) (var buf) (var off) (var n)))
          (ret)))

      ;; Passing alpha-renamed (fn_addr "ext:redact_c") into fn:redact_via_cb exercises array/old subtyping
      (fn "fn:pass_redact_ext" (name "pass_redact_ext") (vis public)
        (params (buf (mut_slice u8)) (off i64) (n i64)) (ret void)
        (requires
          (gte (var off) (i64 0)) (gte (var n) (i64 0))
          (lte (var off) (slice_len (var buf)))
          (lte (var n) (sub (slice_len (var buf)) (var off))))
        (ensures
          (forall (i i64) (range (var off) (add (var off) (var n)))
            (eq (slice_index (var buf) (var i)) (cast u8 (i32 0))))
          (forall (i i64) (range (i64 0) (var off))
            (eq (slice_index (var buf) (var i)) (old (slice_index (var buf) (var i)))))
          (forall (i i64) (range (add (var off) (var n)) (slice_len (var buf)))
            (eq (slice_index (var buf) (var i)) (old (slice_index (var buf) (var i))))))
        (effects ffi read_mem write_mem)
        (body
          (expr (call "fn:redact_via_cb" (var buf) (var off) (var n) (fn_addr "ext:redact_c")))
          (ret))))"""
    assert_ok(d, "g23_pos_dendron_hipaa", src_g23_pos)

    g23_neg_contract_cases = [
        # Negative 1: call_indirect violates callback requires
        ("g23_neg_cb_req", """(module "m" (ir_version 10)
          (fn "fn:f" (name "f") (vis public)
            (params
              (cb (fn_ptr (params (x i64)) (ret i64) (effects)
                (requires (gt (var x) (i64 0)))
                (ensures (gte (var result) (i64 0))))))
            (ret i64)
            (requires (not (fn_ptr_is_null (var cb))))
            (effects)
            (body (ret (call_indirect (var cb) (i64 0))))))"""),

        # Negative 2: call_indirect on contracted fn_ptr_null without non-null proof
        ("g23_neg_cb_null", """(module "m" (ir_version 10)
          (fn "fn:f" (name "f") (vis public) (params) (ret i64) (effects)
            (body
              (let cb (fn_ptr (params (x i64)) (ret i64) (effects)
                        (requires (gt (var x) (i64 0)))
                        (ensures (gte (var result) (i64 0))))
                (fn_ptr_null (fn_ptr (params (x i64)) (ret i64) (effects)
                  (requires (gt (var x) (i64 0)))
                  (ensures (gte (var result) (i64 0))))))
              (ret (call_indirect (var cb) (i64 1))))))"""),

        # Negative 3: weak (fn_addr "fn:weak_impl") missing ensures fails behavioral subtyping
        ("g23_neg_weak_ens", """(module "m" (ir_version 10)
          (fn "fn:use_cb" (name "use_cb") (vis public)
            (params (cb (fn_ptr (params (x i64)) (ret i64) (effects)
              (requires (gte (var x) (i64 0)))
              (ensures (gt (var result) (i64 0))))))
            (ret i64)
            (requires (not (fn_ptr_is_null (var cb))))
            (effects)
            (body (ret (call_indirect (var cb) (i64 5)))))
          (fn "fn:weak_impl" (name "weak_impl") (vis public)
            (params (x i64)) (ret i64) (effects)
            (body (ret (var x))))
          (fn "fn:caller" (name "caller") (vis public) (params) (ret i64) (effects)
            (body (ret (call "fn:use_cb" (fn_addr "fn:weak_impl"))))))"""),

        # Negative 4: strict (fn_addr "fn:strict_req") with stronger requires fails behavioral subtyping
        ("g23_neg_strict_req", """(module "m" (ir_version 10)
          (fn "fn:use_cb" (name "use_cb") (vis public)
            (params (cb (fn_ptr (params (x i64)) (ret i64) (effects)
              (requires (gte (var x) (i64 0)))
              (ensures (gte (var result) (i64 0))))))
            (ret i64)
            (requires (not (fn_ptr_is_null (var cb))))
            (effects)
            (body (ret (call_indirect (var cb) (i64 5)))))
          (fn "fn:strict_req" (name "strict_req") (vis public)
            (params (x i64)) (ret i64)
            (requires (gt (var x) (i64 100)))
            (ensures (gte (var result) (i64 0)))
            (effects)
            (body (ret (var x))))
          (fn "fn:caller" (name "caller") (vis public) (params) (ret i64) (effects)
            (body (ret (call "fn:use_cb" (fn_addr "fn:strict_req"))))))"""),

        # Negative 5: uncontracted fn_ptr passed into contracted fn_ptr param fails
        ("g23_neg_uncontracted_to_contracted", """(module "m" (ir_version 10)
          (fn "fn:use_cb" (name "use_cb") (vis public)
            (params (cb (fn_ptr (params (x i64)) (ret i64) (effects)
              (ensures (gt (var result) (i64 0))))))
            (ret i64)
            (requires (not (fn_ptr_is_null (var cb))))
            (effects)
            (body (ret (call_indirect (var cb) (i64 5)))))
          (fn "fn:caller" (name "caller") (vis public)
            (params (raw (fn_ptr (params i64) (ret i64) (effects))))
            (ret i64)
            (requires (not (fn_ptr_is_null (var raw))))
            (effects)
            (body (ret (call "fn:use_cb" (var raw))))))"""),

        # Negative 6a: contradictory fn_ptr ensures fails consistency guard
        ("g23_neg_fp_unsat_ens", """(module "m" (ir_version 10)
          (fn "fn:f" (name "f") (vis public)
            (params (cb (fn_ptr (params (x i64)) (ret i64) (effects)
              (ensures (gt (var result) (i64 10)) (lt (var result) (i64 5))))))
            (ret i64) (effects) (body (ret (i64 0)))))"""),

        # Negative 6b: unsatisfiable requires-only fn_ptr fails consistency guard
        ("g23_neg_fp_unsat_req_only", """(module "m" (ir_version 10)
          (fn "fn:f" (name "f") (vis public)
            (params (cb (fn_ptr (params (x i64)) (ret i64) (effects)
              (requires (gt (var x) (i64 10)) (lt (var x) (i64 5))))))
            (ret i64) (effects) (body (ret (i64 0)))))"""),

        # Negative 8: HIPAA callback negative counterpart (redact_cb drops tail old(...) framing clause)
        ("g23_neg_cb_drop_tail_frame", """(module "m" (ir_version 10)
          (fn "fn:redact_via_cb" (name "redact_via_cb") (vis public)
            (params
              (buf (mut_slice u8)) (off i64) (n i64)
              (redact_cb (fn_ptr
                (params (b (mut_slice u8)) (s i64) (len i64)) (ret void)
                (effects ffi read_mem write_mem)
                (requires
                  (gte (var s) (i64 0)) (gte (var len) (i64 0))
                  (lte (var s) (slice_len (var b)))
                  (lte (var len) (sub (slice_len (var b)) (var s))))
                (ensures
                  (forall (i i64) (range (var s) (add (var s) (var len)))
                    (eq (slice_index (var b) (var i)) (cast u8 (i32 0))))
                  (forall (i i64) (range (i64 0) (var s))
                    (eq (slice_index (var b) (var i)) (old (slice_index (var b) (var i)))))))))
            (ret void)
            (requires
              (not (fn_ptr_is_null (var redact_cb)))
              (gte (var off) (i64 0)) (gte (var n) (i64 0))
              (lte (var off) (slice_len (var buf)))
              (lte (var n) (sub (slice_len (var buf)) (var off))))
            (ensures
              (forall (i i64) (range (var off) (add (var off) (var n)))
                (eq (slice_index (var buf) (var i)) (cast u8 (i32 0))))
              (forall (i i64) (range (i64 0) (var off))
                (eq (slice_index (var buf) (var i)) (old (slice_index (var buf) (var i)))))
              (forall (i i64) (range (add (var off) (var n)) (slice_len (var buf)))
                (eq (slice_index (var buf) (var i)) (old (slice_index (var buf) (var i))))))
            (effects ffi read_mem write_mem)
            (body
              (expr (call_indirect (var redact_cb) (var buf) (var off) (var n)))
              (ret))))"""),

        # Negative 9: Array/slice forall+old behavioral subtyping rejects weak ext:redact_weak missing tail old(...) frame
        ("g23_neg_arr_subtyping_weak_ext", """(module "m" (ir_version 10)
          (extern "ext:redact_weak" (c_name "redact_weak")
            (params (dst (mut_slice u8)) (start i64) (cnt i64)) (ret void)
            (requires
              (gte (var start) (i64 0)) (gte (var cnt) (i64 0))
              (lte (var start) (slice_len (var dst)))
              (lte (var cnt) (sub (slice_len (var dst)) (var start))))
            (ensures
              (forall (i i64) (range (var start) (add (var start) (var cnt)))
                (eq (slice_index (var dst) (var i)) (cast u8 (i32 0))))
              (forall (i i64) (range (i64 0) (var start))
                (eq (slice_index (var dst) (var i)) (old (slice_index (var dst) (var i))))))
            (effects ffi read_mem write_mem))
          (fn "fn:redact_via_cb" (name "redact_via_cb") (vis public)
            (params
              (buf (mut_slice u8)) (off i64) (n i64)
              (redact_cb (fn_ptr
                (params (b (mut_slice u8)) (s i64) (len i64)) (ret void)
                (effects ffi read_mem write_mem)
                (requires
                  (gte (var s) (i64 0)) (gte (var len) (i64 0))
                  (lte (var s) (slice_len (var b)))
                  (lte (var len) (sub (slice_len (var b)) (var s))))
                (ensures
                  (forall (i i64) (range (var s) (add (var s) (var len)))
                    (eq (slice_index (var b) (var i)) (cast u8 (i32 0))))
                  (forall (i i64) (range (i64 0) (var s))
                    (eq (slice_index (var b) (var i)) (old (slice_index (var b) (var i)))))
                  (forall (i i64) (range (add (var s) (var len)) (slice_len (var b)))
                    (eq (slice_index (var b) (var i)) (old (slice_index (var b) (var i)))))))))
            (ret void)
            (requires
              (not (fn_ptr_is_null (var redact_cb)))
              (gte (var off) (i64 0)) (gte (var n) (i64 0))
              (lte (var off) (slice_len (var buf)))
              (lte (var n) (sub (slice_len (var buf)) (var off))))
            (effects ffi read_mem write_mem)
            (body
              (expr (call_indirect (var redact_cb) (var buf) (var off) (var n)))
              (ret)))
          (fn "fn:pass_weak_ext" (name "pass_weak_ext") (vis public)
            (params (buf (mut_slice u8)) (off i64) (n i64)) (ret void)
            (requires
              (gte (var off) (i64 0)) (gte (var n) (i64 0))
              (lte (var off) (slice_len (var buf)))
              (lte (var n) (sub (slice_len (var buf)) (var off))))
            (effects ffi read_mem write_mem)
            (body
              (expr (call "fn:redact_via_cb" (var buf) (var off) (var n) (fn_addr "ext:redact_weak")))
              (ret))))"""),
    ]
    for name, src in g23_neg_contract_cases:
        assert_fail_stage(d, name, src, "vc", code="contract")

    # Negative 7: Direct AND mutual Landin's knot recursion via (fn_addr ...) + call_indirect with dummy (decreases ...)
    g23_neg_term_cases = [
        ("g23_neg_landin_direct", """(module "m" (ir_version 10)
          (fn "fn:knot" (name "knot") (vis public)
            (params (n i64)) (ret i64)
            (requires (gte (var n) (i64 0)))
            (ensures (eq (var result) (i64 42)))
            (decreases (var n))
            (effects)
            (body
              (let fp (fn_ptr (params (k i64)) (ret i64) (effects)
                        (requires (gte (var k) (i64 0)))
                        (ensures (eq (var result) (i64 42))))
                (fn_addr "fn:knot"))
              (ret (call_indirect (var fp) (var n))))))"""),

        ("g23_neg_landin_mutual", """(module "m" (ir_version 10)
          (fn "fn:ping" (name "ping") (vis public)
            (params (n i64)) (ret i64)
            (requires (gte (var n) (i64 0)))
            (ensures (eq (var result) (i64 42)))
            (decreases (var n))
            (effects)
            (body
              (let fp (fn_ptr (params (k i64)) (ret i64) (effects)
                        (requires (gte (var k) (i64 0)))
                        (ensures (eq (var result) (i64 42))))
                (fn_addr "fn:pong"))
              (ret (call_indirect (var fp) (var n)))))
          (fn "fn:pong" (name "pong") (vis public)
            (params (n i64)) (ret i64)
            (requires (gte (var n) (i64 0)))
            (ensures (eq (var result) (i64 42)))
            (decreases (var n))
            (effects)
            (body
              (let fp (fn_ptr (params (k i64)) (ret i64) (effects)
                        (requires (gte (var k) (i64 0)))
                        (ensures (eq (var result) (i64 42))))
                (fn_addr "fn:ping"))
              (ret (call_indirect (var fp) (var n))))))"""),
    ]
    for name, src in g23_neg_term_cases:
        assert_fail_stage(d, name, src, "vc", code="loop_term")

    # =========================================================================
    # G2.4: Direct & Transitive TCB Assumption Auditing (explain --json & --markdown)
    # =========================================================================
    src_g24_tcb = """(module "g24_tcb" (ir_version 10)
      (struct "ResBox" (vis public) (field fd i64))
      (struct "CbPair" (vis public)
        (field op_opaque (fn_ptr (params i64) (ret i64) (effects)))
        (field op_contracted (fn_ptr (params (v i64)) (ret i64) (effects)
          (ensures (gte (var result) (i64 0))))))

      (extern "ext:redact_c" (c_name "redact_c")
        (params (x i64)) (ret i64)
        (requires (gte (var x) (i64 0)))
        (ensures (gte (var result) (var x)))
        (effects ffi))

      (extern "ext:raw_log" (c_name "raw_log")
        (params (code i64)) (ret void)
        (effects ffi io))

      (extern "ext:c_close_fd" (c_name "c_close_fd")
        (params (fd i64)) (ret void)
        (effects ffi))

      (fn "fn:pure_add" (name "pure_add") (vis public)
        (params (a i64) (b i64)) (ret i64)
        (requires (gte (var a) (i64 0)) (lte (var a) (i64 1000))
                  (gte (var b) (i64 0)) (lte (var b) (i64 1000)))
        (ensures (eq (var result) (add (var a) (var b))))
        (effects)
        (body (ret (add (var a) (var b)))))

      (fn "fn:direct_ext_caller" (name "direct_ext_caller") (vis public)
        (params (x i64)) (ret i64)
        (requires (gte (var x) (i64 0)))
        (ensures (gte (var result) (var x)))
        (effects ffi)
        (body (ret (call "ext:redact_c" (var x)))))

      (fn "fn:rec_a" (name "rec_a") (vis private)
        (params (n i64)
          (cb (fn_ptr (params (v i64)) (ret i64) (effects)
            (ensures (gte (var result) (i64 0))))))
        (ret i64)
        (requires (gte (var n) (i64 0)) (not (fn_ptr_is_null (var cb))))
        (decreases (var n))
        (effects ffi io)
        (body
          (expr (call "ext:raw_log" (var n)))
          (if (lte (var n) (i64 0)) (then (ret (i64 0))))
          (ret (call "fn:rec_b" (sub (var n) (i64 1)) (var cb)))))

      (fn "fn:rec_b" (name "rec_b") (vis private)
        (params (n i64)
          (cb (fn_ptr (params (v i64)) (ret i64) (effects)
            (ensures (gte (var result) (i64 0))))))
        (ret i64)
        (requires (gte (var n) (i64 0)) (not (fn_ptr_is_null (var cb))))
        (decreases (var n))
        (effects ffi io)
        (body
          (let r i64 (call_indirect (var cb) (var n)))
          (if (lte (var n) (i64 0)) (then (ret (var r))))
          (ret (call "fn:rec_a" (sub (var n) (i64 1)) (var cb)))))

      (fn "fn:mixed_indirect" (name "mixed_indirect") (vis private)
        (params (pair (struct "CbPair"))) (ret i64)
        (requires
          (not (fn_ptr_is_null (field (var pair) op_opaque)))
          (not (fn_ptr_is_null (field (var pair) op_contracted))))
        (effects)
        (body
          (let a i64 (call_indirect (field (var pair) op_opaque) (i64 1)))
          (let b i64 (call_indirect (field (var pair) op_contracted) (i64 2)))
          (ret (var b))))

      (fn "fn:drop_res_box" (name "drop_res_box") (vis private)
        (params (p (mut_ref (struct "ResBox")))) (ret void)
        (effects ffi read_mem)
        (body
          (expr (call "ext:c_close_fd" (field (deref (var p)) fd)))
          (ret)))

      (fn "fn:arc_drop_user" (name "arc_drop_user") (vis private)
        (params) (ret i64)
        (effects alloc read_mem)
        (body
          (match (arc_new_with_drop (struct "ResBox") (struct_init "ResBox" (i64 7)) (fn_addr "fn:drop_res_box"))
            (arm "Ok" a (ret (field (deref (arc_deref (var a))) fd)))
            (arm "Err" _ (ret (i64 -1))))))

      (fn "fn:transitive_audit" (name "transitive_audit") (vis public)
        (params
          (n i64)
          (cb (fn_ptr (params (v i64)) (ret i64) (effects)
            (ensures (gte (var result) (i64 0)))))
          (pair (struct "CbPair")))
        (ret i64)
        (requires
          (gte (var n) (i64 0))
          (not (fn_ptr_is_null (var cb)))
          (not (fn_ptr_is_null (field (var pair) op_opaque)))
          (not (fn_ptr_is_null (field (var pair) op_contracted))))
        (effects ffi io alloc read_mem)
        (body
          (let r1 i64 (call "fn:rec_a" (var n) (var cb)))
          (let r2 i64 (call "fn:mixed_indirect" (var pair)))
          (let r3 i64 (call "fn:arc_drop_user"))
          (ret (var r2)))))"""

    assert_ok(d, "g24_tcb_verify", src_g24_tcb)
    p_tcb = write_mod(d, "g24_tcb", src_g24_tcb)

    r_ej = subprocess.run([TELOS, "explain", "--input", p_tcb, "--json"], capture_output=True, text=True, timeout=30)
    assert r_ej.returncode == 0, f"g24 explain --json failed: {r_ej.stderr}"
    try:
        ej = json.loads(r_ej.stdout)
    except json.JSONDecodeError as exc:
        raise AssertionError(f"g24 explain --json invalid JSON: {exc}\n{r_ej.stdout}")
    fn_map = {fn_obj["fn_id"]: fn_obj for fn_obj in ej.get("functions", [])}

    # 1. Pure Telos fn
    f_pure = fn_map["fn:pure_add"]
    assert f_pure["tcb_direct_count"] == 0, f_pure
    assert f_pure["tcb_transitive_count"] == 0, f_pure
    assert f_pure["tcb_uncontracted_count"] == 0, f_pure
    assert f_pure["tcb_assumptions"] == [], f_pure

    # 2. Direct contracted extern caller
    f_dir = fn_map["fn:direct_ext_caller"]
    assert f_dir["tcb_direct_count"] == 1, f_dir
    assert f_dir["tcb_transitive_count"] == 0, f_dir
    assert f_dir["tcb_uncontracted_count"] == 0, f_dir
    assert len(f_dir["tcb_assumptions"]) == 1, f_dir
    d0 = f_dir["tcb_assumptions"][0]
    assert d0["kind"] == "extern" and d0["symbol"] == "ext:redact_c" and d0["c_name"] == "redact_c", d0
    assert d0["is_direct"] is True and d0["has_contract"] is True, d0
    assert len(d0.get("ensures_english", [])) >= 1 and len(d0.get("ensures_sexpr", [])) >= 1, d0

    # 3. Transitive wrapper: cycle-safe, exact counts, opaque sorted before contracted, via_fn accurate
    f_tr = fn_map["fn:transitive_audit"]
    tr_assump = f_tr["tcb_assumptions"]
    assert f_tr["tcb_direct_count"] == 0, f_tr
    assert f_tr["tcb_transitive_count"] == 5, f_tr
    assert f_tr["tcb_uncontracted_count"] == 3, f_tr
    assert f_tr["tcb_direct_count"] + f_tr["tcb_transitive_count"] == len(tr_assump), f_tr
    # Opaque (has_contract=False) MUST precede contracted (has_contract=True) within transitive group
    seen_contracted = False
    for a in tr_assump:
        assert a["is_direct"] is False, a
        if a["has_contract"]:
            seen_contracted = True
        else:
            assert not seen_contracted, f"opaque entry appeared after contracted entry: {tr_assump}"
    # Verify exact (kind, symbol, via_fn, has_contract) tuples
    got_tuples = {(a["kind"], a["symbol"], a["via_fn"], a["has_contract"]) for a in tr_assump}
    exp_tuples = {
        ("extern", "ext:c_close_fd", "fn:drop_res_box", False),
        ("extern", "ext:raw_log", "fn:rec_a", False),
        ("fn_ptr", "indirect_callback", "fn:mixed_indirect", False),
        ("fn_ptr", "cb", "fn:rec_b", True),
        ("fn_ptr", "indirect_callback", "fn:mixed_indirect", True),
    }
    assert got_tuples == exp_tuples, f"TCB entries mismatch:\ngot={got_tuples}\nexp={exp_tuples}"

    # 4. Markdown output checks
    r_em = subprocess.run([TELOS, "explain", "--input", p_tcb, "--markdown"], capture_output=True, text=True, timeout=30)
    assert r_em.returncode == 0, f"g24 explain --markdown failed: {r_em.stderr}"
    md = r_em.stdout
    assert "### Trusted Computing Base (Unverified Assumptions)" in md, md
    assert "_None — 100% pure verified Telos._" in md, md
    assert "**[OPAQUE / UNCONTRACTED]** `ext:c_close_fd` (extern `c_close_fd`, module `g24_tcb`, via `fn:drop_res_box`)" in md, md
    assert "**[CONTRACTED ASSUMPTION]** `ext:redact_c` (extern `redact_c`, module `g24_tcb`, direct)" in md, md

print("OK: Track G2 FFI/callback contracts, consistency guard, behavioral subtyping, soundness & TCB auditing passed")
PY

echo "SELF-HOST FIXED POINT VERIFIED: Stage-2 == Stage-3 (IR + ELF .o bit-for-bit identical)"
