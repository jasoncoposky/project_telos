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

echo "=== [3/6] Stage-1 (Telos) -> Stage-2 (Telos) [self-verifying all 13 modules + LLVM 18 emit] ==="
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

# 8 Fail-Closed Negative Programs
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

expect_reject "1. TypeMismatch"     "$OUT_DIR/telos_stage2" verify --input "$NEG_DIR/neg1_type.telos"
expect_reject "2. UseAfterMove"     "$OUT_DIR/telos_stage2" verify --input "$NEG_DIR/neg2_uam.telos"
expect_reject "3. DivByZero"        "$OUT_DIR/telos_stage2" verify --input "$NEG_DIR/neg3_div0.telos"
expect_reject "4. SliceOutOfBounds" "$OUT_DIR/telos_stage2" verify --input "$NEG_DIR/neg4_oob.telos"
expect_reject "5. SignedOverflow"     "$OUT_DIR/telos_stage2" verify --input "$NEG_DIR/neg5_ovf.telos" --strict-overflow
expect_reject "6. FieldAutoDerefPure" "$OUT_DIR/telos_stage2" verify --input "$NEG_DIR/neg6_field_eff.telos"
expect_reject "7. MoveOwnedField"     "$OUT_DIR/telos_stage2" verify --input "$NEG_DIR/neg7_move_field.telos"
expect_reject "8. BadRecDecreases"    "$OUT_DIR/telos_stage2" verify --input "$NEG_DIR/neg8_rec_dec.telos"

# Fail-closed build gate: rejected program must NOT emit IR artifact
rm -f "$NEG_DIR/should_not_exist.ll"
expect_reject "Fail-closed build (DivByZero)" "$OUT_DIR/telos_stage2" build --input "$NEG_DIR/neg3_div0.telos" --emit-ir "$NEG_DIR/should_not_exist.ll"
if [ -e "$NEG_DIR/should_not_exist.ll" ]; then
    echo "FAIL: fail-closed build emitted artifact on rejected program!" >&2
    exit 1
fi

echo "SELF-HOST FIXED POINT VERIFIED: Stage-2 == Stage-3 (IR + ELF .o bit-for-bit identical)"
