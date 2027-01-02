#!/usr/bin/env bash
set -euo pipefail

TELOS_BIN="${1:?usage: test_proof_tiers.sh <telos_bin>}"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT

make_ws() {
  local dir="$1"
  local ws_name="$2"
  local mod_name="$3"
  mkdir -p "$dir/modules"
  cat > "$dir/telos.workspace.json" <<JSON
{"schema_version":1,"workspace_name":"${ws_name}","default_format":"sexpr","modules":[{"name":"${mod_name}","path":"modules/${mod_name}.telos"}]}
JSON
}

# ---------------------------------------------------------------------------
# Case 1: proven_kernel + protocol with strong public fn & 0 externs -> PASS
#         + ws explain --json + ws build --emit-lib + fmt sexpr/json round-trip
# ---------------------------------------------------------------------------
make_ws "$TMP/pass_kernel" "pass_kernel" "k"
cat > "$TMP/pass_kernel/modules/k.telos" <<'TELOS'
(module "k"
  (ir_version 10)
  (tier proven_kernel)
  (protocol "specs/tla/Demo.tla")
  (fn "fn:clamp01" (name "clamp01") (export_c true) (vis public)
    (params (x i32)) (ret i32) (effects)
    (ensures
      (or (and (lte (var x) (i32 0)) (eq (var result) (i32 0)))
          (and (gt (var x) (i32 0)) (eq (var result) (i32 1)))))
    (body
      (if (lte (var x) (i32 0)) (then (ret (i32 0))) (else (ret (i32 1)))))))
TELOS

OUT1="$("$TELOS_BIN" ws verify --dir "$TMP/pass_kernel")"
python3 - "$OUT1" <<'PY'
import json, sys
d = json.loads(sys.argv[1])
assert d["ok"] is True, d
m = d["module_reports"]["k"]
assert m["ok"] is True, m
assert m["tier"] == "proven_kernel", m
assert m["protocol"] == "specs/tla/Demo.tla", m
PY

EXP1="$("$TELOS_BIN" ws explain --dir "$TMP/pass_kernel" --json)"
python3 - "$EXP1" <<'PY'
import json, sys
d = json.loads(sys.argv[1])
assert d["ok"] is True, d
assert len(d["functions"]) == 1, d
fn = d["functions"][0]
assert fn["tier"] == "proven_kernel", fn
assert fn["protocol"] == "specs/tla/Demo.tla", fn
assert fn["strength"] == "strong", fn
PY

EXP1_MD="$("$TELOS_BIN" ws explain --dir "$TMP/pass_kernel" --markdown)"
python3 - "$EXP1_MD" <<'PY'
import sys
md = sys.argv[1]
assert "- **Tier:** `proven_kernel`" in md, md
assert "**Protocol:** `specs/tla/Demo.tla`" in md, md
PY

"$TELOS_BIN" ws build --dir "$TMP/pass_kernel" --emit-lib "$TMP/pass_kernel/libk.a" >/dev/null
test -s "$TMP/pass_kernel/libk.a"

# Lossless fmt round-trip: sexpr -> sexpr, sexpr -> json -> sexpr
"$TELOS_BIN" fmt --input "$TMP/pass_kernel/modules/k.telos" --to sexpr --out "$TMP/k_rt1.telos"
"$TELOS_BIN" fmt --input "$TMP/pass_kernel/modules/k.telos" --to json --out "$TMP/k_rt.json"
"$TELOS_BIN" fmt --input "$TMP/k_rt.json" --to sexpr --out "$TMP/k_rt2.telos"
python3 - "$TMP/k_rt.json" "$TMP/k_rt1.telos" "$TMP/k_rt2.telos" <<'PY'
import json, sys
j = json.loads(open(sys.argv[1]).read())
assert j.get("tier") == "proven_kernel", j
assert j.get("protocol") == "specs/tla/Demo.tla", j
s1 = open(sys.argv[2]).read()
s2 = open(sys.argv[3]).read()
assert "(tier proven_kernel)" in s1, s1
assert '(protocol "specs/tla/Demo.tla")' in s1, s1
assert s1 == s2, f"round-trip mismatch:\n--- s1 ---\n{s1}\n--- s2 ---\n{s2}"
PY

# ---------------------------------------------------------------------------
# Case 2: proven_policy with strong public fn -> PASS
# ---------------------------------------------------------------------------
make_ws "$TMP/pass_policy" "pass_policy" "p"
cat > "$TMP/pass_policy/modules/p.telos" <<'TELOS'
(module "p"
  (ir_version 10)
  (tier proven_policy)
  (fn "fn:allow_pos" (name "allow_pos") (export_c true) (vis public)
    (params (x i32)) (ret bool) (effects)
    (ensures (eq (var result) (gt (var x) (i32 0))))
    (body
      (ret (gt (var x) (i32 0))))))
TELOS

OUT2="$("$TELOS_BIN" ws verify --dir "$TMP/pass_policy")"
python3 - "$OUT2" <<'PY'
import json, sys
d = json.loads(sys.argv[1])
assert d["ok"] is True, d
m = d["module_reports"]["p"]
assert m["tier"] == "proven_policy", m
assert m["protocol"] == "", m
PY
"$TELOS_BIN" ws build --dir "$TMP/pass_policy" --emit-lib "$TMP/pass_policy/libp.a" >/dev/null
test -s "$TMP/pass_policy/libp.a"

# ---------------------------------------------------------------------------
# Case 3: proven_kernel with unconstrained public fn -> MUST FAIL CLOSED
#         (both ws verify and ws build --emit-lib; NO .a emitted!)
# ---------------------------------------------------------------------------
make_ws "$TMP/fail_unconstrained" "fail_u" "u"
cat > "$TMP/fail_unconstrained/modules/u.telos" <<'TELOS'
(module "u"
  (ir_version 10)
  (tier proven_kernel)
  (fn "fn:id" (name "id_fn") (export_c true) (vis public)
    (params (x i32)) (ret i32) (effects)
    (body (ret (var x)))))
TELOS

set +e
OUT3="$("$TELOS_BIN" ws verify --dir "$TMP/fail_unconstrained" 2>"$TMP/fail_u.err")"
RC3=$?
set -e
if [ "$RC3" -eq 0 ]; then
  echo "FAIL: proven_kernel allowed unconstrained public function in ws verify" >&2
  exit 1
fi
python3 - "$OUT3" <<'PY'
import json, sys
d = json.loads(sys.argv[1])
assert d["ok"] is False, d
assert any("tier_gate:" in diag["message"] for diag in d["diagnostics"]), d
PY

if "$TELOS_BIN" ws build --dir "$TMP/fail_unconstrained" --emit-lib "$TMP/fail_unconstrained/libu.a" >/dev/null 2>&1; then
  echo "FAIL: proven_kernel allowed unconstrained public function in ws build" >&2
  exit 1
fi
if [ -e "$TMP/fail_unconstrained/libu.a" ]; then
  echo "FAIL: ws build emitted libu.a despite tier gate failure" >&2
  exit 1
fi

# ---------------------------------------------------------------------------
# Case 4: proven_kernel with partial public fn -> MUST FAIL CLOSED
# ---------------------------------------------------------------------------
make_ws "$TMP/fail_partial" "fail_part" "part"
cat > "$TMP/fail_partial/modules/part.telos" <<'TELOS'
(module "part"
  (ir_version 10)
  (tier proven_kernel)
  (fn "fn:clamp_lo" (name "clamp_lo") (export_c true) (vis public)
    (params (x i32)) (ret i32) (effects)
    (ensures (gte (var result) (i32 0)))
    (body
      (if (lte (var x) (i32 0)) (then (ret (i32 0))) (else (ret (var x)))))))
TELOS

set +e
OUT4="$("$TELOS_BIN" ws verify --dir "$TMP/fail_partial" 2>"$TMP/fail_part.err")"
RC4=$?
set -e
if [ "$RC4" -eq 0 ]; then
  echo "FAIL: proven_kernel allowed partial public function in ws verify" >&2
  exit 1
fi
python3 - "$OUT4" <<'PY'
import json, sys
d = json.loads(sys.argv[1])
assert d["ok"] is False, d
assert any("tier_gate:" in diag["message"] for diag in d["diagnostics"]), d
PY

if "$TELOS_BIN" ws build --dir "$TMP/fail_partial" --emit-lib "$TMP/fail_partial/libpart.a" >/dev/null 2>&1; then
  echo "FAIL: proven_kernel allowed partial public function in ws build" >&2
  exit 1
fi
if [ -e "$TMP/fail_partial/libpart.a" ]; then
  echo "FAIL: ws build emitted libpart.a despite tier gate failure" >&2
  exit 1
fi

# Also check vacuous and tautological public functions fail proven_kernel
make_ws "$TMP/fail_taut" "fail_taut" "taut"
cat > "$TMP/fail_taut/modules/taut.telos" <<'TELOS'
(module "taut"
  (ir_version 10)
  (tier proven_kernel)
  (fn "fn:taut_id" (name "taut_id") (export_c true) (vis public)
    (params (x i32)) (ret i32) (effects)
    (ensures (eq (var result) (var result)))
    (body (ret (var x)))))
TELOS
if "$TELOS_BIN" ws verify --dir "$TMP/fail_taut" >/dev/null 2>&1; then
  echo "FAIL: proven_kernel allowed tautological public function" >&2
  exit 1
fi

make_ws "$TMP/fail_vac" "fail_vac" "vac"
cat > "$TMP/fail_vac/modules/vac.telos" <<'TELOS'
(module "vac"
  (ir_version 10)
  (tier proven_kernel)
  (fn "fn:vac_id" (name "vac_id") (export_c true) (vis public)
    (params (x i32)) (ret i32) (effects)
    (requires (lt (var x) (i32 0)) (gt (var x) (i32 0)))
    (ensures (eq (var result) (var x)))
    (body (ret (var x)))))
TELOS
if "$TELOS_BIN" ws verify --dir "$TMP/fail_vac" >/dev/null 2>&1; then
  echo "FAIL: proven_kernel allowed vacuous public function" >&2
  exit 1
fi

# ---------------------------------------------------------------------------
# Case 5: explicit verified_safe with uncontracted extern -> MUST FAIL CLOSED
# ---------------------------------------------------------------------------
make_ws "$TMP/fail_extern" "fail_e" "e"
cat > "$TMP/fail_extern/modules/e.telos" <<'TELOS'
(module "e"
  (ir_version 10)
  (tier verified_safe)
  (extern "ext:foo" (c_name "foo") (params (x i32)) (ret i32) (effects ffi))
  (fn "fn:call_foo" (name "call_foo") (export_c true) (vis public)
    (params (x i32)) (ret i32) (effects ffi)
    (body (ret (call "ext:foo" (var x))))))
TELOS

set +e
OUT5="$("$TELOS_BIN" ws verify --dir "$TMP/fail_extern" 2>"$TMP/fail_e.err")"
RC5=$?
set -e
if [ "$RC5" -eq 0 ]; then
  echo "FAIL: verified_safe allowed uncontracted extern in ws verify" >&2
  exit 1
fi
python3 - "$OUT5" <<'PY'
import json, sys
d = json.loads(sys.argv[1])
assert d["ok"] is False, d
assert any("tier_gate: uncontracted extern in module" in diag["message"] for diag in d["diagnostics"]), d
PY

if "$TELOS_BIN" ws build --dir "$TMP/fail_extern" --emit-lib "$TMP/fail_extern/libe.a" >/dev/null 2>&1; then
  echo "FAIL: verified_safe allowed uncontracted extern in ws build" >&2
  exit 1
fi
if [ -e "$TMP/fail_extern/libe.a" ]; then
  echo "FAIL: ws build emitted libe.a despite uncontracted extern" >&2
  exit 1
fi

# Also check proven_kernel with uncontracted extern & strong fn -> MUST FAIL CLOSED
make_ws "$TMP/fail_kernel_extern" "fail_ke" "ke"
cat > "$TMP/fail_kernel_extern/modules/ke.telos" <<'TELOS'
(module "ke"
  (ir_version 10)
  (tier proven_kernel)
  (extern "ext:foo" (c_name "foo") (params (x i32)) (ret i32) (effects ffi))
  (fn "fn:call_foo" (name "call_foo") (export_c true) (vis public)
    (params (x i32)) (ret i32) (effects ffi)
    (ensures (eq (var result) (i32 0)))
    (body
      (let _v i32 (call "ext:foo" (var x)))
      (ret (i32 0)))))
TELOS
if "$TELOS_BIN" ws verify --dir "$TMP/fail_kernel_extern" >/dev/null 2>&1; then
  echo "FAIL: proven_kernel allowed uncontracted extern" >&2
  exit 1
fi
if "$TELOS_BIN" ws sync --dir "$TMP/fail_unconstrained" >/dev/null 2>&1; then
  echo "FAIL: ws sync allowed tier-violating proven_kernel module" >&2
  exit 1
fi

# ---------------------------------------------------------------------------
# Case 6: explicit verified_safe with contracted extern -> MUST PASS
# ---------------------------------------------------------------------------
make_ws "$TMP/pass_extern" "pass_e" "ec"
cat > "$TMP/pass_extern/modules/ec.telos" <<'TELOS'
(module "ec"
  (ir_version 10)
  (tier verified_safe)
  (extern "ext:foo" (c_name "foo") (params (x i32)) (ret i32) (effects ffi)
    (ensures (gte (var result) (i32 0))))
  (fn "fn:call_foo" (name "call_foo") (export_c true) (vis public)
    (params (x i32)) (ret i32) (effects ffi)
    (body (ret (call "ext:foo" (var x))))))
TELOS

OUT6="$("$TELOS_BIN" ws verify --dir "$TMP/pass_extern")"
python3 - "$OUT6" <<'PY'
import json, sys
d = json.loads(sys.argv[1])
assert d["ok"] is True, d
m = d["module_reports"]["ec"]
assert m["tier"] == "verified_safe", m
assert m["protocol"] == "", m
PY

# ---------------------------------------------------------------------------
# Case 7: Unknown/duplicate tier & bad/duplicate protocol -> parse FAIL CLOSED
# ---------------------------------------------------------------------------
make_ws "$TMP/bad_tier" "bad_t" "bt"
cat > "$TMP/bad_tier/modules/bt.telos" <<'TELOS'
(module "bt"
  (ir_version 10)
  (tier bogus)
  (fn "fn:f" (name "f") (export_c false) (vis public)
    (params) (ret i32) (effects) (body (ret (i32 0)))))
TELOS
set +e
OUT7A="$("$TELOS_BIN" ws verify --dir "$TMP/bad_tier" 2>"$TMP/bad_tier.err")"
RC7A=$?
set -e
if [ "$RC7A" -eq 0 ]; then
  echo "FAIL: unknown tier bogus was accepted" >&2
  exit 1
fi
python3 - "$OUT7A" <<'PY'
import json, sys
d = json.loads(sys.argv[1])
assert d["ok"] is False, d
assert any("bad tier" in diag["message"] for diag in d["diagnostics"]), d
PY

make_ws "$TMP/dup_tier" "dup_t" "dt"
cat > "$TMP/dup_tier/modules/dt.telos" <<'TELOS'
(module "dt"
  (ir_version 10)
  (tier verified_safe)
  (tier proven_kernel)
  (fn "fn:f" (name "f") (export_c false) (vis public)
    (params) (ret i32) (effects) (body (ret (i32 0)))))
TELOS
if "$TELOS_BIN" ws verify --dir "$TMP/dup_tier" >/dev/null 2>&1; then
  echo "FAIL: duplicate tier was accepted" >&2
  exit 1
fi

make_ws "$TMP/bad_proto" "bad_p" "bp"
cat > "$TMP/bad_proto/modules/bp.telos" <<'TELOS'
(module "bp"
  (ir_version 10)
  (protocol "")
  (fn "fn:f" (name "f") (export_c false) (vis public)
    (params) (ret i32) (effects) (body (ret (i32 0)))))
TELOS
set +e
OUT7C="$("$TELOS_BIN" ws verify --dir "$TMP/bad_proto" 2>"$TMP/bad_proto.err")"
RC7C=$?
set -e
if [ "$RC7C" -eq 0 ]; then
  echo "FAIL: empty protocol was accepted" >&2
  exit 1
fi
python3 - "$OUT7C" <<'PY'
import json, sys
d = json.loads(sys.argv[1])
assert d["ok"] is False, d
assert any("bad protocol" in diag["message"] for diag in d["diagnostics"]), d
PY

make_ws "$TMP/dup_proto" "dup_p" "dp"
cat > "$TMP/dup_proto/modules/dp.telos" <<'TELOS'
(module "dp"
  (ir_version 10)
  (protocol "specs/tla/A.tla")
  (protocol "specs/tla/B.tla")
  (fn "fn:f" (name "f") (export_c false) (vis public)
    (params) (ret i32) (effects) (body (ret (i32 0)))))
TELOS
if "$TELOS_BIN" ws verify --dir "$TMP/dup_proto" >/dev/null 2>&1; then
  echo "FAIL: duplicate protocol was accepted" >&2
  exit 1
fi

# Non-string protocol in S-expr + invalid tier/protocol in JSON input
make_ws "$TMP/non_str_proto" "ns_p" "nsp"
cat > "$TMP/non_str_proto/modules/nsp.telos" <<'TELOS'
(module "nsp"
  (ir_version 10)
  (protocol 123)
  (fn "fn:f" (name "f") (export_c false) (vis public)
    (params) (ret i32) (effects) (body (ret (i32 0)))))
TELOS
if "$TELOS_BIN" ws verify --dir "$TMP/non_str_proto" >/dev/null 2>&1; then
  echo "FAIL: non-string protocol was accepted" >&2
  exit 1
fi

cat > "$TMP/bad_tier.json" <<'JSON'
{"ir_version":10,"module_name":"btj","tier":"bogus","externs":[],"functions":[],"tests":[]}
JSON
if "$TELOS_BIN" fmt --input "$TMP/bad_tier.json" --to sexpr >/dev/null 2>&1; then
  echo "FAIL: JSON with bogus tier was accepted" >&2
  exit 1
fi

cat > "$TMP/bad_proto.json" <<'JSON'
{"ir_version":10,"module_name":"bpj","protocol":"","externs":[],"functions":[],"tests":[]}
JSON
if "$TELOS_BIN" fmt --input "$TMP/bad_proto.json" --to sexpr >/dev/null 2>&1; then
  echo "FAIL: JSON with empty protocol was accepted" >&2
  exit 1
fi

# ---------------------------------------------------------------------------
# Case 8: Legacy module (omitted tier) with uncontracted extern + unconstrained fn -> PASS
# ---------------------------------------------------------------------------
make_ws "$TMP/legacy_ok" "legacy_ok" "leg"
cat > "$TMP/legacy_ok/modules/leg.telos" <<'TELOS'
(module "leg"
  (ir_version 10)
  (extern "ext:bar" (c_name "bar") (params (x i32)) (ret i32) (effects ffi))
  (fn "fn:call_bar" (name "call_bar") (export_c true) (vis public)
    (params (x i32)) (ret i32) (effects ffi)
    (body (ret (call "ext:bar" (var x))))))
TELOS

OUT8="$("$TELOS_BIN" ws verify --dir "$TMP/legacy_ok")"
python3 - "$OUT8" <<'PY'
import json, sys
d = json.loads(sys.argv[1])
assert d["ok"] is True, d
m = d["module_reports"]["leg"]
assert m["tier"] == "verified_safe", m
assert m["protocol"] == "", m
PY

# ---------------------------------------------------------------------------
# Case 9: Transitive uncontracted extern imported from tier-0 helper -> FAIL CLOSED
# ---------------------------------------------------------------------------
mkdir -p "$TMP/fail_trans/modules"
cat > "$TMP/fail_trans/telos.workspace.json" <<'JSON'
{"schema_version":1,"workspace_name":"fail_trans","default_format":"sexpr","modules":[
  {"name":"helper","path":"modules/helper.telos"},
  {"name":"kern","path":"modules/kern.telos"}
]}
JSON
cat > "$TMP/fail_trans/modules/helper.telos" <<'TELOS'
(module "helper"
  (ir_version 10)
  (extern "ext:opaque_c" (c_name "opaque_c") (params (x i32)) (ret i32) (effects ffi))
  (fn "fn:wrap_opaque" (name "wrap_opaque") (export_c false) (vis public)
    (params (x i32)) (ret i32) (effects ffi)
    (ensures (eq (var result) (i32 0)))
    (body
      (let _v i32 (call "ext:opaque_c" (var x)))
      (ret (i32 0)))))
TELOS
cat > "$TMP/fail_trans/modules/kern.telos" <<'TELOS'
(module "kern"
  (ir_version 10)
  (tier proven_kernel)
  (import "helper" (as "h"))
  (fn "fn:entry" (name "entry") (export_c true) (vis public)
    (params (x i32)) (ret i32) (effects ffi)
    (ensures (eq (var result) (i32 0)))
    (body
      (ret (call "h::fn:wrap_opaque" (var x))))))
TELOS

set +e
OUT9="$("$TELOS_BIN" ws verify --dir "$TMP/fail_trans" 2>"$TMP/fail_trans.err")"
RC9=$?
set -e
if [ "$RC9" -eq 0 ]; then
  echo "FAIL: proven_kernel allowed transitive uncontracted extern from tier-0 helper" >&2
  exit 1
fi
python3 - "$OUT9" <<'PY'
import json, sys
d = json.loads(sys.argv[1])
assert d["ok"] is False, d
assert any("tier_gate: uncontracted TCB dependency" in diag["message"] for diag in d["diagnostics"]), d
PY
if "$TELOS_BIN" ws build --dir "$TMP/fail_trans" --emit-lib "$TMP/fail_trans/libk.a" >/dev/null 2>&1; then
  echo "FAIL: ws build allowed transitive uncontracted extern" >&2
  exit 1
fi
test ! -e "$TMP/fail_trans/libk.a"

# ---------------------------------------------------------------------------
# Case 10: Uncontracted fn_ptr call_indirect inside proven_kernel -> FAIL CLOSED
# ---------------------------------------------------------------------------
make_ws "$TMP/fail_fnptr" "fail_fnptr" "fp"
cat > "$TMP/fail_fnptr/modules/fp.telos" <<'TELOS'
(module "fp"
  (ir_version 10)
  (tier proven_kernel)
  (fn "fn:invoke_cb" (name "invoke_cb") (export_c false) (vis public)
    (params (cb (fn_ptr (params (x i32)) (ret i32) (effects))) (x i32))
    (ret i32) (effects)
    (requires (not (fn_ptr_is_null (var cb))))
    (ensures (eq (var result) (i32 0)))
    (body
      (let _r i32 (call_indirect (var cb) (var x)))
      (ret (i32 0)))))
TELOS

set +e
OUT10="$("$TELOS_BIN" ws verify --dir "$TMP/fail_fnptr" 2>"$TMP/fail_fnptr.err")"
RC10=$?
set -e
if [ "$RC10" -eq 0 ]; then
  echo "FAIL: proven_kernel allowed uncontracted fn_ptr call_indirect" >&2
  exit 1
fi
python3 - "$OUT10" <<'PY'
import json, sys
d = json.loads(sys.argv[1])
assert d["ok"] is False, d
assert any("tier_gate: uncontracted TCB dependency" in diag["message"] for diag in d["diagnostics"]), d
PY

# ---------------------------------------------------------------------------
# Case 11: Trivial extern contracts (bool true) & (eq result result) -> FAIL CLOSED
#          and ws explain --json agrees (tcb_uncontracted_count >= 1)
# ---------------------------------------------------------------------------
make_ws "$TMP/fail_triv_true" "fail_tt" "tt"
cat > "$TMP/fail_triv_true/modules/tt.telos" <<'TELOS'
(module "tt"
  (ir_version 10)
  (tier verified_safe)
  (extern "ext:foo" (c_name "foo") (params (x i32)) (ret i32) (effects ffi)
    (ensures (bool true)))
  (fn "fn:call_foo" (name "call_foo") (export_c true) (vis public)
    (params (x i32)) (ret i32) (effects ffi)
    (body (ret (call "ext:foo" (var x))))))
TELOS
if "$TELOS_BIN" ws verify --dir "$TMP/fail_triv_true" >/dev/null 2>&1; then
  echo "FAIL: verified_safe accepted trivial (ensures (bool true)) on extern" >&2
  exit 1
fi
EXP11A="$("$TELOS_BIN" ws explain --dir "$TMP/fail_triv_true" --json)"
python3 - "$EXP11A" <<'PY'
import json, sys
d = json.loads(sys.argv[1])
assert d["ok"] is True and d["functions"][0]["tcb_uncontracted_count"] == 1, d
PY

make_ws "$TMP/fail_triv_refl" "fail_tr" "tr"
cat > "$TMP/fail_triv_refl/modules/tr.telos" <<'TELOS'
(module "tr"
  (ir_version 10)
  (tier verified_safe)
  (extern "ext:foo" (c_name "foo") (params (x i32)) (ret i32) (effects ffi)
    (ensures (eq (var result) (var result))))
  (fn "fn:call_foo" (name "call_foo") (export_c true) (vis public)
    (params (x i32)) (ret i32) (effects ffi)
    (body (ret (call "ext:foo" (var x))))))
TELOS
if "$TELOS_BIN" ws verify --dir "$TMP/fail_triv_refl" >/dev/null 2>&1; then
  echo "FAIL: verified_safe accepted reflexive (eq result result) on extern" >&2
  exit 1
fi
EXP11B="$("$TELOS_BIN" ws explain --dir "$TMP/fail_triv_refl" --json)"
python3 - "$EXP11B" <<'PY'
import json, sys
d = json.loads(sys.argv[1])
assert d["ok"] is True and d["functions"][0]["tcb_uncontracted_count"] == 1, d
PY

# ---------------------------------------------------------------------------
# Case 12: Non-scalar struct-returning fn with (ensures (eq result result)) -> FAIL CLOSED
# ---------------------------------------------------------------------------
make_ws "$TMP/fail_struct_taut" "fail_st" "st"
cat > "$TMP/fail_struct_taut/modules/st.telos" <<'TELOS'
(module "st"
  (ir_version 10)
  (tier proven_kernel)
  (struct "Box" (vis public) (field v i32))
  (fn "fn:mk_box" (name "mk_box") (export_c false) (vis public)
    (params (x i32)) (ret (struct "Box")) (effects)
    (ensures (eq (var result) (var result)))
    (body (ret (struct_init "Box" (var x))))))
TELOS
if "$TELOS_BIN" ws verify --dir "$TMP/fail_struct_taut" >/dev/null 2>&1; then
  echo "FAIL: proven_kernel accepted struct-returning fn with reflexive (eq result result)" >&2
  exit 1
fi
EXP12="$("$TELOS_BIN" ws explain --dir "$TMP/fail_struct_taut" --json)"
python3 - "$EXP12" <<'PY'
import json, sys
d = json.loads(sys.argv[1])
assert d["ok"] is True and d["functions"][0]["strength"] == "tautological", d
PY

# ---------------------------------------------------------------------------
# Case 13: Duplicate JSON keys, non-string JSON values, whitespace/control-char protocols
# ---------------------------------------------------------------------------
cat > "$TMP/dup_tier.json" <<'JSON'
{"ir_version":10,"module_name":"dtj","tier":"verified_safe","tier":"proven_kernel","externs":[],"functions":[],"tests":[]}
JSON
if "$TELOS_BIN" fmt --input "$TMP/dup_tier.json" --to sexpr >/dev/null 2>&1; then
  echo "FAIL: JSON with duplicate tier key was accepted" >&2
  exit 1
fi

cat > "$TMP/dup_proto.json" <<'JSON'
{"ir_version":10,"module_name":"dpj","protocol":"specs/a.tla","protocol":"specs/b.tla","externs":[],"functions":[],"tests":[]}
JSON
if "$TELOS_BIN" fmt --input "$TMP/dup_proto.json" --to sexpr >/dev/null 2>&1; then
  echo "FAIL: JSON with duplicate protocol key was accepted" >&2
  exit 1
fi

cat > "$TMP/non_str_tier.json" <<'JSON'
{"ir_version":10,"module_name":"nstj","tier":123,"externs":[],"functions":[],"tests":[]}
JSON
if "$TELOS_BIN" fmt --input "$TMP/non_str_tier.json" --to sexpr >/dev/null 2>&1; then
  echo "FAIL: JSON with numeric tier was accepted" >&2
  exit 1
fi

cat > "$TMP/ws_proto.json" <<'JSON'
{"ir_version":10,"module_name":"wspj","protocol":"   ","externs":[],"functions":[],"tests":[]}
JSON
if "$TELOS_BIN" fmt --input "$TMP/ws_proto.json" --to sexpr >/dev/null 2>&1; then
  echo "FAIL: JSON with whitespace-only protocol was accepted" >&2
  exit 1
fi

cat > "$TMP/ctrl_proto.json" <<'JSON'
{"ir_version":10,"module_name":"cpj","protocol":"specs/a\nb.tla","externs":[],"functions":[],"tests":[]}
JSON
if "$TELOS_BIN" fmt --input "$TMP/ctrl_proto.json" --to sexpr >/dev/null 2>&1; then
  echo "FAIL: JSON with control-char protocol was accepted" >&2
  exit 1
fi

make_ws "$TMP/ws_proto_sexpr" "ws_ps" "wsps"
cat > "$TMP/ws_proto_sexpr/modules/wsps.telos" <<'TELOS'
(module "wsps"
  (ir_version 10)
  (protocol "   ")
  (fn "fn:f" (name "f") (export_c false) (vis public)
    (params) (ret i32) (effects) (body (ret (i32 0)))))
TELOS
if "$TELOS_BIN" ws verify --dir "$TMP/ws_proto_sexpr" >/dev/null 2>&1; then
  echo "FAIL: S-expr whitespace-only protocol was accepted" >&2
  exit 1
fi

make_ws "$TMP/ctrl_proto_sexpr" "ct_ps" "ctps"
cat > "$TMP/ctrl_proto_sexpr/modules/ctps.telos" <<'TELOS'
(module "ctps"
  (ir_version 10)
  (protocol "a\nb")
  (fn "fn:f" (name "f") (export_c false) (vis public)
    (params) (ret i32) (effects) (body (ret (i32 0)))))
TELOS
if "$TELOS_BIN" ws verify --dir "$TMP/ctrl_proto_sexpr" >/dev/null 2>&1; then
  echo "FAIL: S-expr control-char protocol was accepted" >&2
  exit 1
fi

# ---------------------------------------------------------------------------
# Case 14: Warm-cache tier escalation (tier 0 warm cache -> tier proven_kernel -> FAIL)
# ---------------------------------------------------------------------------
make_ws "$TMP/warm_escalate" "warm_esc" "we"
cat > "$TMP/warm_escalate/modules/we.telos" <<'TELOS'
(module "we"
  (ir_version 10)
  (fn "fn:id" (name "id_fn") (export_c true) (vis public)
    (params (x i32)) (ret i32) (effects)
    (body (ret (var x)))))
TELOS
"$TELOS_BIN" ws verify --dir "$TMP/warm_escalate" >/dev/null
cat > "$TMP/warm_escalate/modules/we.telos" <<'TELOS'
(module "we"
  (ir_version 10)
  (tier proven_kernel)
  (fn "fn:id" (name "id_fn") (export_c true) (vis public)
    (params (x i32)) (ret i32) (effects)
    (body (ret (var x)))))
TELOS
if "$TELOS_BIN" ws verify --dir "$TMP/warm_escalate" >/dev/null 2>&1; then
  echo "FAIL: warm-cache tier escalation to proven_kernel bypassed tier gate" >&2
  exit 1
fi

# ---------------------------------------------------------------------------
# Case 15: ir_version 7 + tier + protocol lossless round-trip
# ---------------------------------------------------------------------------
cat > "$TMP/v7_mod.telos" <<'TELOS'
(module "v7k"
  (ir_version 7)
  (tier proven_kernel)
  (protocol "specs/tla/V7.tla")
  (fn "fn:id1" (name "id1") (export_c true) (vis public)
    (params (x i32)) (ret i32) (effects)
    (ensures (eq (var result) (var x)))
    (body (ret (var x)))))
TELOS
"$TELOS_BIN" fmt --input "$TMP/v7_mod.telos" --to json --out "$TMP/v7_mod.json"
"$TELOS_BIN" fmt --input "$TMP/v7_mod.json" --to sexpr --out "$TMP/v7_mod_rt.telos"
python3 - "$TMP/v7_mod.json" "$TMP/v7_mod_rt.telos" <<'PY'
import json, sys
j = json.loads(open(sys.argv[1]).read())
assert j["ir_version"] == 7 and j["tier"] == "proven_kernel" and j["protocol"] == "specs/tla/V7.tla", j
s = open(sys.argv[2]).read()
assert "(ir_version 7)" in s and "(tier proven_kernel)" in s and '(protocol "specs/tla/V7.tla")' in s, s
PY

# ---------------------------------------------------------------------------
# Case 16: Negative --emit-obj, --emit-ir, --emit-header checks (zero outputs on fail)
# ---------------------------------------------------------------------------
if "$TELOS_BIN" ws build --dir "$TMP/fail_unconstrained" \
    --emit-ir "$TMP/fail_unconstrained/u.ll" \
    --emit-obj "$TMP/fail_unconstrained/u.o" \
    --emit-header "$TMP/fail_unconstrained/u.h" >/dev/null 2>&1; then
  echo "FAIL: ws build with --emit-ir/--emit-obj/--emit-header succeeded on tier gate failure" >&2
  exit 1
fi
test ! -e "$TMP/fail_unconstrained/u.ll"
test ! -e "$TMP/fail_unconstrained/u.o"
test ! -e "$TMP/fail_unconstrained/u.h"

echo "PASS test_proof_tiers (all 16 cases)"
