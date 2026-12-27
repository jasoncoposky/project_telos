#include "cli_commands.hpp"
#include "cli_common.hpp"
#include "mcp_server.hpp"

#include <iostream>
#include <string_view>

int main(int argc, char** argv) {
    if (argc < 2) {
        telos::cli::print_usage(std::cerr);
        return 1;
    }

    const std::string_view cmd = argv[1];
    if (cmd == "-h" || cmd == "--help") {
        telos::cli::print_usage(std::cout);
        return 0;
    }
    if (cmd == "--version") {
        std::cout << "telos " << telos::cli::kTelosVersion << "\n";
        return 0;
    }
    if (cmd == "--stdio" || cmd == "mcp") {
        telos::cli::SealerConfig sealer_cfg;
        for (int i = 2; i < argc; ++i) {
            const std::string_view arg = argv[i];
            if (cmd == "mcp" && arg == "--stdio") {
                continue;
            }
            if (arg == "--key-file") {
                if (i + 1 >= argc) {
                    std::cerr << "Error: --key-file requires a path\n";
                    return 1;
                }
                sealer_cfg.key_file = argv[++i];
            } else if (arg == "--key-id") {
                if (i + 1 >= argc) {
                    std::cerr << "Error: --key-id requires a string\n";
                    return 1;
                }
                sealer_cfg.key_id = argv[++i];
            } else if (arg == "--allow-unkeyed") {
                sealer_cfg.allow_unkeyed = true;
            } else {
                std::cerr << "Error: unknown argument '" << arg << "' for '" << cmd << "'\n";
                return 1;
            }
        }
        return telos::cli::run_mcp_stdio(sealer_cfg);
    }
    if (cmd == "schema") {
        return telos::cli::cmd_schema(argc, argv);
    }
    if (cmd == "fmt") {
        return telos::cli::cmd_fmt(argc, argv);
    }
    if (cmd == "verify") {
        return telos::cli::cmd_verify(argc, argv);
    }
    if (cmd == "patch") {
        return telos::cli::cmd_patch(argc, argv);
    }
    if (cmd == "run") {
        return telos::cli::cmd_run(argc, argv);
    }
    if (cmd == "build") {
        return telos::cli::cmd_build(argc, argv);
    }
    if (cmd == "test") {
        return telos::cli::cmd_test(argc, argv);
    }
    if (cmd == "synth-tests") {
        return telos::cli::cmd_synth_tests(argc, argv);
    }
    if (cmd == "synth-invariants") {
        return telos::cli::cmd_synth_invariants(argc, argv);
    }
    if (cmd == "mutate") {
        return telos::cli::cmd_mutate(argc, argv);
    }
    if (cmd == "explain") {
        return telos::cli::cmd_explain(argc, argv);
    }
    if (cmd == "ws") {
        return telos::cli::cmd_workspace(argc, argv);
    }

    std::cerr << "Error: unknown subcommand '" << cmd << "'\n";
    telos::cli::print_usage(std::cerr);
    return 1;
}
