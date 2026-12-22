#pragma once

#include "telos/verifier.hpp"

#include "dendron/schema.hpp"
#include "dendron/synth.hpp"

#include <functional>
#include <memory>
#include <string>
#include <string_view>

namespace telos {

inline constexpr std::string_view kTelosSynthProfileName = "telos.ir.v1";

[[nodiscard]] std::string build_telos_json_schema();
[[nodiscard]] std::shared_ptr<const dendron::Schema> telos_synth_schema();
// Register the "telos.ir.v1" Dendron synthesis profile.
// - `on_verified_report`, when non-empty, is invoked for every decoded module on BOTH
//   verification pass and verification failure paths (before early return) so CLI/MCP
//   error payloads can always include partial verification reports.
// - `on_verified_module`, when non-empty, is invoked only after full verification and
//   canonical Lite3 encoding succeed.
void register_telos_synth_profile(
    dendron::synth::SynthesisRegistry& registry,
    TelosVerifyOptions default_opts = {},
    std::function<void(const TelosVerificationReport&)> on_verified_report = {},
    std::function<void(std::shared_ptr<const VerifiedTelosModule>)> on_verified_module = {});

}  // namespace telos
