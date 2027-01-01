# TelosMacros.cmake — Transitional CMake / Ninja Integration for Project Telos Workspaces
#
# Requires CMake >= 3.20 (and Ninja >= 1.10 or Unix Makefiles) for native DEPFILE
# incremental dependency tracking; older CMake versions or other generators fall
# back cleanly to file(GLOB_RECURSE CONFIGURE_DEPENDS).
#
# Provides:
#   telos_add_library(<target_name>
#       WORKSPACE <dir_containing_telos_workspace_json>
#       [OPT O0|O2|O3]
#       [CPU <cpu_name>]
#       [LTO]
#       [TELOS_BIN <path_to_telos>]
#       [OUTPUT_DIR <dir>]
#   )
#
#   telos_add_executable(<target_name>
#       WORKSPACE <dir_containing_telos_workspace_json>
#       [ENTRY_MODULE <module_name>]
#       [ENTRY_FN <fn_name>]
#       [OPT O0|O2|O3]
#       [CPU <cpu_name>]
#       [LTO]
#       [TELOS_BIN <path_to_telos>]
#       [OUTPUT_DIR <dir>]
#       [EXCLUDE_FROM_ALL]
#   )

include_guard(GLOBAL)

set(_TELOS_MACROS_DIR "${CMAKE_CURRENT_LIST_DIR}")

cmake_policy(PUSH)
if(POLICY CMP0116)
    cmake_policy(SET CMP0116 NEW)
endif()

function(_telos_resolve_binary out_var explicit_bin)
    if(explicit_bin)
        if(EXISTS "${explicit_bin}" AND NOT IS_DIRECTORY "${explicit_bin}")
            get_filename_component(_resolved "${explicit_bin}" ABSOLUTE)
            set(${out_var} "${_resolved}" PARENT_SCOPE)
            return()
        endif()
        unset(_explicit_prog CACHE)
        if(CMAKE_VERSION VERSION_GREATER_EQUAL "3.21")
            find_program(_explicit_prog NAMES "${explicit_bin}" NO_CACHE)
        else()
            find_program(_explicit_prog NAMES "${explicit_bin}")
        endif()
        set(_found_explicit "${_explicit_prog}")
        unset(_explicit_prog CACHE)
        if(_found_explicit AND NOT IS_DIRECTORY "${_found_explicit}")
            set(${out_var} "${_found_explicit}" PARENT_SCOPE)
            return()
        endif()
        message(FATAL_ERROR "TelosMacros: explicit TELOS_BIN '${explicit_bin}' does not exist or is a directory")
    endif()

    if(DEFINED TELOS_BIN AND NOT "${TELOS_BIN}" STREQUAL "")
        if(EXISTS "${TELOS_BIN}" AND NOT IS_DIRECTORY "${TELOS_BIN}")
            get_filename_component(_resolved "${TELOS_BIN}" ABSOLUTE)
            set(${out_var} "${_resolved}" PARENT_SCOPE)
            return()
        endif()
        message(FATAL_ERROR "TelosMacros: TELOS_BIN='${TELOS_BIN}' does not exist or is a directory")
    endif()

    set(_sibling_bin "${_TELOS_MACROS_DIR}/../build/telos")
    if(EXISTS "${_sibling_bin}" AND NOT IS_DIRECTORY "${_sibling_bin}")
        get_filename_component(_resolved "${_sibling_bin}" ABSOLUTE)
        set(${out_var} "${_resolved}" PARENT_SCOPE)
        return()
    endif()

    find_program(TELOS_EXECUTABLE NAMES telos)
    if(TELOS_EXECUTABLE AND NOT IS_DIRECTORY "${TELOS_EXECUTABLE}")
        set(${out_var} "${TELOS_EXECUTABLE}" PARENT_SCOPE)
        return()
    endif()

    message(FATAL_ERROR
        "TelosMacros: could not locate 'telos' compiler binary. "
        "Pass TELOS_BIN <path>, set -DTELOS_BIN=<path>, build project_telos/build/telos, "
        "or add 'telos' to PATH.")
endfunction()

function(_telos_validate_common_args fn_name ws_in opt_in cpu_in ws_abs_out opt_out)
    if(NOT ws_in)
        message(FATAL_ERROR "${fn_name}: WORKSPACE <dir> is required")
    endif()
    get_filename_component(_ws_abs "${ws_in}" ABSOLUTE)
    if(NOT EXISTS "${_ws_abs}/telos.workspace.json")
        message(FATAL_ERROR
            "${fn_name}: WORKSPACE '${_ws_abs}' does not contain telos.workspace.json")
    endif()

    if(NOT opt_in)
        set(_opt "O2")
    else()
        set(_opt "${opt_in}")
    endif()
    if(NOT _opt MATCHES "^(O0|O2|O3)$")
        message(FATAL_ERROR "${fn_name}: OPT must be O0, O2, or O3 (got '${_opt}')")
    endif()

    if(cpu_in AND NOT cpu_in MATCHES "^[A-Za-z0-9][A-Za-z0-9._-]*$")
        message(FATAL_ERROR
            "${fn_name}: invalid CPU '${cpu_in}' (must match ^[A-Za-z0-9][A-Za-z0-9._-]*$)")
    endif()

    set(${ws_abs_out} "${_ws_abs}" PARENT_SCOPE)
    set(${opt_out} "${_opt}" PARENT_SCOPE)
endfunction()

function(_telos_depfile_supported out_var)
    if(CMAKE_VERSION VERSION_GREATER_EQUAL "3.20" AND
       (CMAKE_GENERATOR MATCHES "Ninja" OR CMAKE_GENERATOR MATCHES "Unix Makefiles"))
        set(${out_var} TRUE PARENT_SCOPE)
    else()
        set(${out_var} FALSE PARENT_SCOPE)
    endif()
endfunction()

function(_telos_register_job_pool out_clause)
    if(CMAKE_GENERATOR MATCHES "Ninja")
        get_property(_pool_registered GLOBAL PROPERTY _TELOS_JOB_POOL_REGISTERED)
        if(NOT _pool_registered)
            set_property(GLOBAL APPEND PROPERTY JOB_POOLS telos_ws_build=1)
            set_property(GLOBAL PROPERTY _TELOS_JOB_POOL_REGISTERED TRUE)
        endif()
        set(${out_clause} JOB_POOL telos_ws_build PARENT_SCOPE)
    else()
        set(${out_clause} "" PARENT_SCOPE)
    endif()
endfunction()

function(_telos_serialize_workspace_target ws_abs helper_target)
    get_filename_component(_ws_canon "${ws_abs}" REALPATH)
    string(MD5 _ws_hash "${_ws_canon}")
    set(_prop_name "_TELOS_WS_LAST_TARGET_${_ws_hash}")
    get_property(_prev_target GLOBAL PROPERTY "${_prop_name}")
    if(_prev_target AND TARGET "${_prev_target}")
        add_dependencies("${helper_target}" "${_prev_target}")
    endif()
    set_property(GLOBAL PROPERTY "${_prop_name}" "${helper_target}")
endfunction()

function(telos_add_library target_name)
    set(options LTO)
    set(oneValueArgs WORKSPACE OPT CPU TELOS_BIN OUTPUT_DIR)
    set(multiValueArgs "")
    cmake_parse_arguments(ARG "${options}" "${oneValueArgs}" "${multiValueArgs}" ${ARGN})

    if(ARG_UNPARSED_ARGUMENTS)
        message(FATAL_ERROR
            "telos_add_library(${target_name}): unexpected arguments: ${ARG_UNPARSED_ARGUMENTS}")
    endif()

    _telos_resolve_binary(_telos_bin "${ARG_TELOS_BIN}")
    _telos_validate_common_args(
        "telos_add_library(${target_name})" "${ARG_WORKSPACE}" "${ARG_OPT}" "${ARG_CPU}" _ws_abs _opt)

    if(ARG_OUTPUT_DIR)
        get_filename_component(_out_dir "${ARG_OUTPUT_DIR}" ABSOLUTE)
    else()
        set(_out_dir "${CMAKE_CURRENT_BINARY_DIR}/telos_out/${target_name}")
    endif()

    # Ensure output/include directory exists at configure time for IMPORTED target validation
    file(MAKE_DIRECTORY "${_out_dir}")

    set(_out_lib "${_out_dir}/lib${target_name}.a")
    set(_out_hdr "${_out_dir}/${target_name}.h")
    set(_out_dep "${_out_dir}/${target_name}.d")

    set(_build_cmd
        "${_telos_bin}" ws build
        --dir "${_ws_abs}"
        "-${_opt}"
    )
    if(ARG_CPU)
        list(APPEND _build_cmd --cpu "${ARG_CPU}")
    endif()
    if(ARG_LTO)
        list(APPEND _build_cmd --lto)
    endif()
    list(APPEND _build_cmd
        --emit-lib "${_out_lib}"
        --emit-header "${_out_hdr}"
    )

    set(_depends "${_ws_abs}/telos.workspace.json")
    set(_depfile_clause)
    _telos_depfile_supported(_use_depfile)
    if(_use_depfile)
        list(APPEND _build_cmd --depfile "${_out_dep}")
        set(_depfile_clause DEPFILE "${_out_dep}")
    else()
        file(GLOB_RECURSE _fallback_mods CONFIGURE_DEPENDS
            "${_ws_abs}/*.telos"
            "${_ws_abs}/*.telos.json"
        )
        list(APPEND _depends ${_fallback_mods})
    endif()

    _telos_register_job_pool(_job_pool_clause)
    find_package(Threads REQUIRED)

    add_custom_command(
        OUTPUT "${_out_lib}" "${_out_hdr}"
        COMMAND "${CMAKE_COMMAND}" -E make_directory "${_out_dir}"
        COMMAND ${_build_cmd}
        DEPENDS ${_depends}
        ${_depfile_clause}
        ${_job_pool_clause}
        COMMENT "Building verified Telos workspace library '${target_name}' (-${_opt})"
        VERBATIM
    )

    set(_helper_target "${target_name}_telos_build")
    add_custom_target("${_helper_target}"
        DEPENDS "${_out_lib}" "${_out_hdr}"
    )
    _telos_serialize_workspace_target("${_ws_abs}" "${_helper_target}")

    add_library("${target_name}" STATIC IMPORTED GLOBAL)
    set_target_properties("${target_name}" PROPERTIES
        IMPORTED_LOCATION "${_out_lib}"
        INTERFACE_INCLUDE_DIRECTORIES "${_out_dir}"
        INTERFACE_LINK_LIBRARIES "Threads::Threads"
    )
    add_dependencies("${target_name}" "${_helper_target}")
endfunction()

function(telos_add_executable target_name)
    set(options EXCLUDE_FROM_ALL LTO)
    set(oneValueArgs WORKSPACE ENTRY_MODULE ENTRY_FN OPT CPU TELOS_BIN OUTPUT_DIR)
    set(multiValueArgs "")
    cmake_parse_arguments(ARG "${options}" "${oneValueArgs}" "${multiValueArgs}" ${ARGN})

    if(ARG_UNPARSED_ARGUMENTS)
        message(FATAL_ERROR
            "telos_add_executable(${target_name}): unexpected arguments: ${ARG_UNPARSED_ARGUMENTS}")
    endif()

    _telos_resolve_binary(_telos_bin "${ARG_TELOS_BIN}")
    _telos_validate_common_args(
        "telos_add_executable(${target_name})" "${ARG_WORKSPACE}" "${ARG_OPT}" "${ARG_CPU}" _ws_abs _opt)

    if(ARG_OUTPUT_DIR)
        get_filename_component(_out_dir "${ARG_OUTPUT_DIR}" ABSOLUTE)
    else()
        set(_out_dir "${CMAKE_CURRENT_BINARY_DIR}/telos_out/${target_name}")
    endif()

    file(MAKE_DIRECTORY "${_out_dir}")

    # Distinct basename (.bin) avoids CMake IMPORTED executable target-name <-> OUTPUT cycle
    set(_out_exe "${_out_dir}/${target_name}.bin${CMAKE_EXECUTABLE_SUFFIX}")
    set(_out_dep "${_out_dir}/${target_name}.d")

    set(_build_cmd
        "${_telos_bin}" ws build
        --dir "${_ws_abs}"
        "-${_opt}"
    )
    if(ARG_CPU)
        list(APPEND _build_cmd --cpu "${ARG_CPU}")
    endif()
    if(ARG_LTO)
        list(APPEND _build_cmd --lto)
    endif()
    if(ARG_ENTRY_MODULE)
        list(APPEND _build_cmd --entry-module "${ARG_ENTRY_MODULE}")
    endif()
    if(ARG_ENTRY_FN)
        list(APPEND _build_cmd --entry-fn "${ARG_ENTRY_FN}")
    endif()
    list(APPEND _build_cmd
        --emit-exe "${_out_exe}"
    )

    set(_depends "${_ws_abs}/telos.workspace.json")
    set(_depfile_clause)
    _telos_depfile_supported(_use_depfile)
    if(_use_depfile)
        list(APPEND _build_cmd --depfile "${_out_dep}")
        set(_depfile_clause DEPFILE "${_out_dep}")
    else()
        file(GLOB_RECURSE _fallback_mods CONFIGURE_DEPENDS
            "${_ws_abs}/*.telos"
            "${_ws_abs}/*.telos.json"
        )
        list(APPEND _depends ${_fallback_mods})
    endif()

    _telos_register_job_pool(_job_pool_clause)

    add_custom_command(
        OUTPUT "${_out_exe}"
        COMMAND "${CMAKE_COMMAND}" -E make_directory "${_out_dir}"
        COMMAND ${_build_cmd}
        DEPENDS ${_depends}
        ${_depfile_clause}
        ${_job_pool_clause}
        COMMENT "Building verified Telos workspace executable '${target_name}' (-${_opt})"
        VERBATIM
    )

    set(_helper_target "${target_name}_telos_build")
    set(_all_flag ALL)
    if(ARG_EXCLUDE_FROM_ALL)
        set(_all_flag)
    endif()
    add_custom_target("${_helper_target}" ${_all_flag}
        DEPENDS "${_out_exe}"
    )
    _telos_serialize_workspace_target("${_ws_abs}" "${_helper_target}")

    add_executable("${target_name}" IMPORTED GLOBAL)
    set_target_properties("${target_name}" PROPERTIES
        IMPORTED_LOCATION "${_out_exe}"
    )
    add_dependencies("${target_name}" "${_helper_target}")
endfunction()

cmake_policy(POP)

if(EXISTS "${_TELOS_MACROS_DIR}/TelosModelcheck.cmake")
    include("${_TELOS_MACROS_DIR}/TelosModelcheck.cmake")
endif()
