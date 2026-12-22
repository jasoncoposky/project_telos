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
void register_telos_synth_profile(
    dendron::synth::SynthesisRegistry& registry,
    TelosVerifyOptions default_opts = {},
    std::function<void(const TelosVerificationReport&)> on_verified_report = {},
    std::function<void(std::shared_ptr<const VerifiedTelosModule>)> on_verified_module = {});

}  // namespace telos
