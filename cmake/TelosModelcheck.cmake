# TelosModelcheck.cmake — Transitive Specular TLA+ Model Checking Bridge for Telos Workspaces
#
# Automatically discovers `project_dendron/tools/specular/specular_run.py` and
# `tla2tools.jar` so any Telos-consuming repository inherits Specular dual-loop
# model checking via CTest.
#
# Provides:
#   telos_add_modelcheck_test(
#       NAME <test_name>
#       SPEC <path/to/Spec.tla>
#       CFG <path/to/Spec.cfg>
#       [TRACE_SPEC <path/to/SpecTrace.tla>]
#       [TRACE_CFG <path/to/SpecTrace.cfg>]
#       [TRACE_FILE <path/to/trace.ndjson>]
#       [EXPECTED_ACTIONS <Act1,Act2,...>]
#       [WORKERS <N>]
#       [TIMEOUT <seconds>]
#       [DENDRON_ROOT <path/to/project_dendron>]
#       [TLA2TOOLS_JAR <path/to/tla2tools.jar>]
#       [REQUIRED]
#   )
#
# When REQUIRED is omitted and a runtime prerequisite (python3, java,
# specular_run.py, or tla2tools.jar) is missing, registers a CTest stub exiting
# with SKIP_RETURN_CODE 77 so CTest reports "Not Run" rather than silently
# omitting the verification gate.

include_guard(GLOBAL)

set(_TELOS_MODELCHECK_DIR "${CMAKE_CURRENT_LIST_DIR}")

function(_telos_resolve_specular runner_out jar_out explicit_dendron_root explicit_jar)
    set(_found_root "")
    set(_found_runner "")
    if(explicit_dendron_root)
        if(EXISTS "${explicit_dendron_root}/tools/specular/specular_run.py")
            get_filename_component(_found_root "${explicit_dendron_root}" ABSOLUTE)
            set(_found_runner "${_found_root}/tools/specular/specular_run.py")
        endif()
    else()
        set(_candidates)
        if(DEFINED DENDRON_ROOT AND NOT "${DENDRON_ROOT}" STREQUAL "")
            list(APPEND _candidates "${DENDRON_ROOT}")
        endif()
        if(DEFINED DENDRON_DIR AND NOT "${DENDRON_DIR}" STREQUAL "")
            list(APPEND _candidates "${DENDRON_DIR}")
        endif()
        if(DEFINED ENV{DENDRON_ROOT} AND NOT "$ENV{DENDRON_ROOT}" STREQUAL "")
            list(APPEND _candidates "$ENV{DENDRON_ROOT}")
        endif()
        list(APPEND _candidates
            "${CMAKE_CURRENT_SOURCE_DIR}/../project_dendron"
            "${CMAKE_CURRENT_SOURCE_DIR}/../../project_dendron"
            "${_TELOS_MODELCHECK_DIR}/../../project_dendron"
        )
        foreach(_cand IN LISTS _candidates)
            if(EXISTS "${_cand}/tools/specular/specular_run.py")
                get_filename_component(_found_root "${_cand}" ABSOLUTE)
                set(_found_runner "${_found_root}/tools/specular/specular_run.py")
                break()
            endif()
        endforeach()
    endif()

    set(_found_jar "")
    if(explicit_jar)
        if(EXISTS "${explicit_jar}")
            get_filename_component(_found_jar "${explicit_jar}" ABSOLUTE)
        endif()
    elseif(DEFINED TLA2TOOLS_JAR AND EXISTS "${TLA2TOOLS_JAR}")
        get_filename_component(_found_jar "${TLA2TOOLS_JAR}" ABSOLUTE)
    elseif(DEFINED ENV{TLA2TOOLS_JAR} AND EXISTS "$ENV{TLA2TOOLS_JAR}")
        get_filename_component(_found_jar "$ENV{TLA2TOOLS_JAR}" ABSOLUTE)
    elseif(_found_root AND EXISTS "${_found_root}/tools/specular/cache/tla2tools.jar")
        set(_found_jar "${_found_root}/tools/specular/cache/tla2tools.jar")
    endif()

    set(${runner_out} "${_found_runner}" PARENT_SCOPE)
    set(${jar_out} "${_found_jar}" PARENT_SCOPE)
endfunction()

function(telos_add_modelcheck_test)
    set(options REQUIRED)
    set(oneValueArgs
        NAME
        SPEC
        CFG
        TRACE_SPEC
        TRACE_CFG
        TRACE_FILE
        EXPECTED_ACTIONS
        WORKERS
        TIMEOUT
        DENDRON_ROOT
        TLA2TOOLS_JAR
    )
    set(multiValueArgs "")
    cmake_parse_arguments(ARG "${options}" "${oneValueArgs}" "${multiValueArgs}" ${ARGN})

    if(ARG_UNPARSED_ARGUMENTS)
        message(FATAL_ERROR
            "telos_add_modelcheck_test: unexpected arguments: ${ARG_UNPARSED_ARGUMENTS}")
    endif()
    if(NOT ARG_NAME)
        message(FATAL_ERROR "telos_add_modelcheck_test: NAME is required")
    endif()
    if(NOT ARG_SPEC)
        message(FATAL_ERROR "telos_add_modelcheck_test(${ARG_NAME}): SPEC is required")
    endif()
    if(NOT ARG_CFG)
        message(FATAL_ERROR "telos_add_modelcheck_test(${ARG_NAME}): CFG is required")
    endif()

    get_filename_component(_spec_abs "${ARG_SPEC}" ABSOLUTE BASE_DIR "${CMAKE_CURRENT_SOURCE_DIR}")
    get_filename_component(_cfg_abs "${ARG_CFG}" ABSOLUTE BASE_DIR "${CMAKE_CURRENT_SOURCE_DIR}")
    if(NOT EXISTS "${_spec_abs}")
        message(FATAL_ERROR
            "telos_add_modelcheck_test(${ARG_NAME}): SPEC '${_spec_abs}' does not exist")
    endif()
    if(NOT EXISTS "${_cfg_abs}")
        message(FATAL_ERROR
            "telos_add_modelcheck_test(${ARG_NAME}): CFG '${_cfg_abs}' does not exist")
    endif()

    if(ARG_TRACE_SPEC)
        get_filename_component(_trace_spec_abs "${ARG_TRACE_SPEC}" ABSOLUTE BASE_DIR "${CMAKE_CURRENT_SOURCE_DIR}")
        if(NOT EXISTS "${_trace_spec_abs}")
            message(FATAL_ERROR
                "telos_add_modelcheck_test(${ARG_NAME}): TRACE_SPEC '${_trace_spec_abs}' does not exist")
        endif()
    endif()
    if(ARG_TRACE_CFG)
        get_filename_component(_trace_cfg_abs "${ARG_TRACE_CFG}" ABSOLUTE BASE_DIR "${CMAKE_CURRENT_SOURCE_DIR}")
        if(NOT EXISTS "${_trace_cfg_abs}")
            message(FATAL_ERROR
                "telos_add_modelcheck_test(${ARG_NAME}): TRACE_CFG '${_trace_cfg_abs}' does not exist")
        endif()
    endif()

    _telos_resolve_specular(_runner _jar "${ARG_DENDRON_ROOT}" "${ARG_TLA2TOOLS_JAR}")
    find_program(_telos_mc_python3 NAMES python3)
    find_program(_telos_mc_java NAMES java)

    if(NOT _runner OR NOT _telos_mc_python3 OR NOT _telos_mc_java OR NOT _jar)
        set(_msg "SKIP: telos_add_modelcheck_test(${ARG_NAME}): missing prerequisite (python3='${_telos_mc_python3}', java='${_telos_mc_java}', specular_run.py='${_runner}', tla2tools.jar='${_jar}')")
        if(ARG_REQUIRED)
            message(FATAL_ERROR "${_msg}")
        else()
            message(STATUS "${_msg}")
            add_test(NAME "${ARG_NAME}"
                COMMAND sh -c "\"$0\" -E echo \"$1\"; exit 77"
                        "${CMAKE_COMMAND}" "${_msg}")
            set_tests_properties("${ARG_NAME}" PROPERTIES
                SKIP_RETURN_CODE 77
                LABELS "modelcheck;specular"
            )
            if(ARG_TRACE_SPEC AND ARG_TRACE_CFG AND ARG_TRACE_FILE)
                add_test(NAME "${ARG_NAME}_trace"
                    COMMAND sh -c "\"$0\" -E echo \"$1\"; exit 77"
                            "${CMAKE_COMMAND}" "${_msg}")
                set_tests_properties("${ARG_NAME}_trace" PROPERTIES
                    SKIP_RETURN_CODE 77
                    LABELS "modelcheck;specular;trace"
                )
            endif()
            return()
        endif()
    endif()

    if(ARG_TIMEOUT)
        set(_timeout "${ARG_TIMEOUT}")
    else()
        set(_timeout 120)
    endif()

    if(ARG_WORKERS)
        set(_workers "${ARG_WORKERS}")
    else()
        set(_workers 2)
    endif()

    set(_cmd
        "${_telos_mc_python3}" "${_runner}"
        --mode check
        --spec "${_spec_abs}"
        --cfg "${_cfg_abs}"
        --workers "${_workers}"
        --timeout "${_timeout}"
    )
    if(_jar)
        list(APPEND _cmd --tla2tools "${_jar}")
    endif()

    add_test(NAME "${ARG_NAME}" COMMAND ${_cmd})
    set_tests_properties("${ARG_NAME}" PROPERTIES
        TIMEOUT "${_timeout}"
        LABELS "modelcheck;specular"
    )

    if(ARG_TRACE_SPEC AND ARG_TRACE_CFG AND ARG_TRACE_FILE)
        get_filename_component(_trace_file_abs "${ARG_TRACE_FILE}" ABSOLUTE BASE_DIR "${CMAKE_CURRENT_SOURCE_DIR}")
        set(_trace_cmd
            "${_telos_mc_python3}" "${_runner}"
            --mode validate-trace
            --spec "${_spec_abs}"
            --trace-spec "${_trace_spec_abs}"
            --trace-cfg "${_trace_cfg_abs}"
            --trace "${_trace_file_abs}"
            --workers "${_workers}"
            --timeout "${_timeout}"
        )
        if(ARG_EXPECTED_ACTIONS)
            list(APPEND _trace_cmd --expected-actions "${ARG_EXPECTED_ACTIONS}")
        endif()
        if(_jar)
            list(APPEND _trace_cmd --tla2tools "${_jar}")
        endif()
        add_test(NAME "${ARG_NAME}_trace" COMMAND ${_trace_cmd})
        set_tests_properties("${ARG_NAME}_trace" PROPERTIES
            TIMEOUT "${_timeout}"
            LABELS "modelcheck;specular;trace"
        )
    endif()
endfunction()
