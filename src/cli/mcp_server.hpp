#pragma once

#include "cli_common.hpp"

#include <array>
#include <cstddef>
#include <string>

namespace telos::cli {

enum class LineReadStatus {
    Ok,
    Eof,
    LineTooLong,
    IoError,
};

class BoundedLineReader {
public:
    explicit BoundedLineReader(int fd, size_t max_bytes);

    LineReadStatus read_line(std::string& out_line);

private:
    int fd_;
    size_t max_bytes_;
    std::array<char, 8192> buf_{};
    size_t pos_ = 0;
    size_t len_ = 0;
};

int run_mcp_stdio(const SealerConfig& sealer_cfg);

}  // namespace telos::cli
