#pragma once

#include "telos/ir.hpp"

#include "buffer.hpp"
#include "dendron/synth.hpp"

#include <cstddef>
#include <cstdint>
#include <span>
#include <string>
#include <string_view>
#include <vector>

namespace telos {

inline constexpr uint32_t kMaxIrDepth = 128;
inline constexpr size_t kMaxWireBytes = 1048576;

template <typename T>
struct CodecResult {
    bool ok = false;
    T value{};
    std::vector<dendron::synth::RepairDiagnostic> diagnostics;
};

[[nodiscard]] std::string encode_json(const TelosModule& mod);
[[nodiscard]] CodecResult<TelosModule> decode_json(std::string_view json);

[[nodiscard]] CodecResult<lite3cpp::Buffer> encode_lite3(const TelosModule& mod);
[[nodiscard]] CodecResult<TelosModule> decode_lite3(const lite3cpp::Buffer& buf);
[[nodiscard]] CodecResult<TelosModule> decode_lite3(std::span<const uint8_t> bytes);

[[nodiscard]] std::string encode_sexpr(const TelosModule& mod);
[[nodiscard]] std::string encode_expr_sexpr(const Expr& expr);
[[nodiscard]] CodecResult<TelosModule> decode_sexpr(std::string_view sexpr);

[[nodiscard]] CodecResult<TelosModule> decode_telos_auto(std::string_view text);

[[nodiscard]] std::string encode_patch_json(const TelosPatch& patch);
[[nodiscard]] CodecResult<TelosPatch> decode_patch_json(std::string_view json);

[[nodiscard]] std::string sexpr_grammar_spec();

}  // namespace telos
