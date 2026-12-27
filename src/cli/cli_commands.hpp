#pragma once

#include <iostream>

namespace telos::cli {

void print_usage(std::ostream& os = std::cerr);

int cmd_schema(int argc, char** argv);
int cmd_fmt(int argc, char** argv);
int cmd_verify(int argc, char** argv);
int cmd_patch(int argc, char** argv);
int cmd_run(int argc, char** argv);
int cmd_build(int argc, char** argv);
int cmd_test(int argc, char** argv);
int cmd_synth_tests(int argc, char** argv);
int cmd_synth_invariants(int argc, char** argv);
int cmd_mutate(int argc, char** argv);
int cmd_explain(int argc, char** argv);
int cmd_workspace(int argc, char** argv);

}  // namespace telos::cli
