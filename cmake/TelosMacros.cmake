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
#       [PROOF_TIER verified_safe|proven_policy|proven_kernel]
#       [PROOF_KEY <priv.pem>]
#       [PROOF_KEY_ID <id>]
#       [PROOF_TRUST_ROOT <pub.pem>]
#       [PROOF_CERT <path.proofcert>]
#       [PROOF_CERT_VERIFY]
#       [PROOF_REQUIRE_SPECULAR]
#       [PROOFCERT_BIN <path_to_dendron_proofcert>]
#       [CVC5_BIN <path_to_cvc5>]
#       [PROOF_MODULE <module_name>]
#       [PROOF_SPECULAR_JSON <path.json>]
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

function(_telos_resolve_proofcert_binary out_var explicit_bin)
    if(explicit_bin)
        if(EXISTS "${explicit_bin}" AND NOT IS_DIRECTORY "${explicit_bin}")
            get_filename_component(_resolved "${explicit_bin}" ABSOLUTE)
            set(${out_var} "${_resolved}" PARENT_SCOPE)
            return()
        endif()
        unset(_explicit_pc CACHE)
        if(CMAKE_VERSION VERSION_GREATER_EQUAL "3.21")
            find_program(_explicit_pc NAMES "${explicit_bin}" NO_CACHE)
        else()
            find_program(_explicit_pc NAMES "${explicit_bin}")
        endif()
        set(_found_explicit_pc "${_explicit_pc}")
        unset(_explicit_pc CACHE)
        if(_found_explicit_pc AND NOT IS_DIRECTORY "${_found_explicit_pc}")
            set(${out_var} "${_found_explicit_pc}" PARENT_SCOPE)
            return()
        endif()
        message(FATAL_ERROR
            "TelosMacros: explicit PROOFCERT_BIN '${explicit_bin}' does not exist or is a directory")
    endif()

    if(DEFINED DENDRON_PROOFCERT_BIN AND NOT "${DENDRON_PROOFCERT_BIN}" STREQUAL "")
        if(EXISTS "${DENDRON_PROOFCERT_BIN}" AND NOT IS_DIRECTORY "${DENDRON_PROOFCERT_BIN}")
            get_filename_component(_resolved "${DENDRON_PROOFCERT_BIN}" ABSOLUTE)
            set(${out_var} "${_resolved}" PARENT_SCOPE)
            return()
        endif()
        message(FATAL_ERROR
            "TelosMacros: DENDRON_PROOFCERT_BIN='${DENDRON_PROOFCERT_BIN}' does not exist or is a directory")
    endif()

    set(_sibling_pc "${_TELOS_MACROS_DIR}/../../project_dendron/build/dendron-proofcert")
    if(EXISTS "${_sibling_pc}" AND NOT IS_DIRECTORY "${_sibling_pc}")
        get_filename_component(_resolved "${_sibling_pc}" ABSOLUTE)
        set(${out_var} "${_resolved}" PARENT_SCOPE)
        return()
    endif()

    find_program(DENDRON_PROOFCERT_EXECUTABLE NAMES dendron-proofcert)
    if(DENDRON_PROOFCERT_EXECUTABLE AND NOT IS_DIRECTORY "${DENDRON_PROOFCERT_EXECUTABLE}")
        set(${out_var} "${DENDRON_PROOFCERT_EXECUTABLE}" PARENT_SCOPE)
        return()
    endif()

    message(FATAL_ERROR
        "TelosMacros: could not locate 'dendron-proofcert' CLI binary. "
        "Pass PROOFCERT_BIN <path>, set -DDENDRON_PROOFCERT_BIN=<path>, "
        "build project_dendron/build/dendron-proofcert, or add 'dendron-proofcert' to PATH.")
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
    set(options LTO PROOF_CERT_VERIFY PROOF_REQUIRE_SPECULAR)
    set(oneValueArgs
        WORKSPACE OPT CPU TELOS_BIN OUTPUT_DIR
        PROOF_TIER PROOF_KEY PROOF_KEY_ID PROOF_TRUST_ROOT PROOF_CERT
        PROOFCERT_BIN CVC5_BIN PROOF_MODULE PROOF_SPECULAR_JSON
    )
    set(multiValueArgs "")
    cmake_parse_arguments(ARG "${options}" "${oneValueArgs}" "${multiValueArgs}" ${ARGN})

    if(ARG_UNPARSED_ARGUMENTS)
        message(FATAL_ERROR
            "telos_add_library(${target_name}): unexpected arguments: ${ARG_UNPARSED_ARGUMENTS}")
    endif()

    _telos_resolve_binary(_telos_bin "${ARG_TELOS_BIN}")
    _telos_validate_common_args(
        "telos_add_library(${target_name})" "${ARG_WORKSPACE}" "${ARG_OPT}" "${ARG_CPU}" _ws_abs _opt)

    # Validate optional link-time ProofCert attestation arguments (fail-closed at configure time)
    if(ARG_PROOF_TIER AND NOT ARG_PROOF_TIER MATCHES "^(verified_safe|proven_policy|proven_kernel)$")
        message(FATAL_ERROR
            "telos_add_library(${target_name}): invalid PROOF_TIER '${ARG_PROOF_TIER}' "
            "(expected verified_safe, proven_policy, or proven_kernel)")
    endif()

    if(ARG_PROOF_MODULE AND NOT ARG_PROOF_MODULE MATCHES "^[A-Za-z0-9_][A-Za-z0-9_.-]*$")
        message(FATAL_ERROR
            "telos_add_library(${target_name}): invalid PROOF_MODULE '${ARG_PROOF_MODULE}' "
            "(must match ^[A-Za-z0-9_][A-Za-z0-9_.-]*$)")
    endif()

    set(_enable_proof_issue FALSE)
    set(_enable_proof_verify FALSE)
    set(_proof_key_abs "")
    set(_proof_trust_root_abs "")
    set(_proof_specular_abs "")
    set(_cvc5_bin_abs "")

    if(ARG_PROOF_KEY)
        if(NOT ARG_PROOF_TIER)
            message(FATAL_ERROR
                "telos_add_library(${target_name}): PROOF_KEY requires PROOF_TIER")
        endif()
        if(NOT ARG_PROOF_KEY_ID)
            message(FATAL_ERROR
                "telos_add_library(${target_name}): PROOF_KEY requires PROOF_KEY_ID")
        endif()
        get_filename_component(_proof_key_abs "${ARG_PROOF_KEY}" ABSOLUTE)
        if(NOT EXISTS "${_proof_key_abs}" OR IS_DIRECTORY "${_proof_key_abs}")
            message(FATAL_ERROR
                "telos_add_library(${target_name}): PROOF_KEY '${_proof_key_abs}' does not exist or is a directory")
        endif()
        set(_enable_proof_issue TRUE)
    endif()

    if(ARG_PROOF_CERT_VERIFY OR ARG_PROOF_TRUST_ROOT)
        if(NOT ARG_PROOF_TIER)
            message(FATAL_ERROR
                "telos_add_library(${target_name}): PROOF_CERT_VERIFY / PROOF_TRUST_ROOT requires PROOF_TIER")
        endif()
        if(NOT ARG_PROOF_TRUST_ROOT)
            message(FATAL_ERROR
                "telos_add_library(${target_name}): PROOF_CERT_VERIFY requires PROOF_TRUST_ROOT <pub.pem>")
        endif()
        get_filename_component(_proof_trust_root_abs "${ARG_PROOF_TRUST_ROOT}" ABSOLUTE)
        if(NOT EXISTS "${_proof_trust_root_abs}" OR IS_DIRECTORY "${_proof_trust_root_abs}")
            message(FATAL_ERROR
                "telos_add_library(${target_name}): PROOF_TRUST_ROOT '${_proof_trust_root_abs}' does not exist or is a directory")
        endif()
        set(_enable_proof_verify TRUE)
    endif()

    if((ARG_PROOF_TIER OR ARG_PROOF_CERT OR ARG_PROOF_MODULE OR ARG_PROOF_KEY_ID OR
        ARG_PROOF_SPECULAR_JSON OR ARG_PROOF_REQUIRE_SPECULAR) AND
       NOT _enable_proof_issue AND NOT _enable_proof_verify)
        message(FATAL_ERROR
            "telos_add_library(${target_name}): PROOF_* options require PROOF_KEY (issuance) "
            "and/or PROOF_CERT_VERIFY + PROOF_TRUST_ROOT (verification)")
    endif()

    if((ARG_PROOF_SPECULAR_JSON OR ARG_PROOF_MODULE) AND NOT _enable_proof_issue)
        message(FATAL_ERROR
            "telos_add_library(${target_name}): PROOF_MODULE and PROOF_SPECULAR_JSON require PROOF_KEY (issuance)")
    endif()

    if(ARG_PROOF_REQUIRE_SPECULAR AND NOT _enable_proof_verify)
        message(FATAL_ERROR
            "telos_add_library(${target_name}): PROOF_REQUIRE_SPECULAR requires PROOF_CERT_VERIFY / PROOF_TRUST_ROOT")
    endif()

    if(ARG_PROOF_SPECULAR_JSON)
        get_filename_component(_proof_specular_abs "${ARG_PROOF_SPECULAR_JSON}" ABSOLUTE)
        if(NOT EXISTS "${_proof_specular_abs}" OR IS_DIRECTORY "${_proof_specular_abs}")
            message(FATAL_ERROR
                "telos_add_library(${target_name}): PROOF_SPECULAR_JSON '${_proof_specular_abs}' does not exist or is a directory")
        endif()
    endif()

    if(ARG_CVC5_BIN)
        get_filename_component(_cvc5_bin_abs "${ARG_CVC5_BIN}" ABSOLUTE)
        if(NOT EXISTS "${_cvc5_bin_abs}" OR IS_DIRECTORY "${_cvc5_bin_abs}")
            message(FATAL_ERROR
                "telos_add_library(${target_name}): CVC5_BIN '${_cvc5_bin_abs}' does not exist or is a directory")
        endif()
    endif()

    if(_enable_proof_verify AND NOT _enable_proof_issue)
        if(NOT ARG_PROOF_CERT)
            message(FATAL_ERROR
                "telos_add_library(${target_name}): verify-only mode (without PROOF_KEY) requires PROOF_CERT <file.proofcert>")
        endif()
        get_filename_component(_verify_cert_abs "${ARG_PROOF_CERT}" ABSOLUTE)
        if(NOT EXISTS "${_verify_cert_abs}" OR IS_DIRECTORY "${_verify_cert_abs}")
            message(FATAL_ERROR
                "telos_add_library(${target_name}): PROOF_CERT '${_verify_cert_abs}' does not exist or is a directory")
        endif()
    endif()

    if(_enable_proof_issue OR _enable_proof_verify)
        _telos_resolve_proofcert_binary(_proofcert_bin "${ARG_PROOFCERT_BIN}")
    endif()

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

    set(_helper_depends "${_out_lib}" "${_out_hdr}")

    if(_enable_proof_issue OR _enable_proof_verify)
        if(ARG_PROOF_CERT)
            get_filename_component(_out_cert "${ARG_PROOF_CERT}" ABSOLUTE)
        else()
            set(_out_cert "${_out_dir}/lib${target_name}.a.proofcert")
        endif()
    endif()

    if(_enable_proof_issue)
        get_filename_component(_out_cert_dir "${_out_cert}" DIRECTORY)
        set(_issue_cmd
            "${_proofcert_bin}" issue
            --workspace "${_ws_abs}"
            --artifact "${_out_lib}"
            --tier "${ARG_PROOF_TIER}"
            --priv-key "${_proof_key_abs}"
            --key-id "${ARG_PROOF_KEY_ID}"
            --out "${_out_cert}"
            --telos-bin "${_telos_bin}"
        )
        set(_issue_depends "${_out_lib}" "${_proof_key_abs}" "${_ws_abs}/telos.workspace.json")
        if(ARG_PROOF_MODULE)
            list(APPEND _issue_cmd --module "${ARG_PROOF_MODULE}")
        endif()
        if(_cvc5_bin_abs)
            list(APPEND _issue_cmd --cvc5-bin "${_cvc5_bin_abs}")
        endif()
        if(_proof_specular_abs)
            list(APPEND _issue_cmd --specular-json "${_proof_specular_abs}")
            list(APPEND _issue_depends "${_proof_specular_abs}")
        endif()

        add_custom_command(
            OUTPUT "${_out_cert}"
            COMMAND "${CMAKE_COMMAND}" -E make_directory "${_out_cert_dir}"
            COMMAND ${_issue_cmd}
            DEPENDS ${_issue_depends}
            ${_job_pool_clause}
            COMMENT "Issuing ${ARG_PROOF_TIER} ProofCert for Telos library '${target_name}'"
            VERBATIM
        )
        list(APPEND _helper_depends "${_out_cert}")
    endif()

    if(_enable_proof_verify)
        set(_out_manifest_hdr "${_out_dir}/${target_name}_proofcert_manifest.h")
        string(REGEX REPLACE "[^A-Za-z0-9_]" "_" _manifest_sym "${target_name}")
        string(REGEX REPLACE "_+" "_" _manifest_sym "${_manifest_sym}")
        string(REGEX REPLACE "^_+" "" _manifest_sym "${_manifest_sym}")
        string(REGEX REPLACE "_+$" "" _manifest_sym "${_manifest_sym}")
        if("${_manifest_sym}" STREQUAL "")
            set(_manifest_sym "Target")
        elseif(_manifest_sym MATCHES "^[0-9]")
            set(_manifest_sym "T_${_manifest_sym}")
        endif()
        set(_manifest_sym "${_manifest_sym}_")

        set(_verify_cmd
            "${_proofcert_bin}" emit-manifest-header
            --cert "${_out_cert}"
            --artifact "${_out_lib}"
            --pub-key "${_proof_trust_root_abs}"
            --min-tier "${ARG_PROOF_TIER}"
            --out "${_out_manifest_hdr}"
            --symbol "${_manifest_sym}"
        )
        if(ARG_PROOF_KEY_ID)
            list(APPEND _verify_cmd --key-id "${ARG_PROOF_KEY_ID}")
        endif()
        if(ARG_PROOF_REQUIRE_SPECULAR)
            list(APPEND _verify_cmd --require-specular)
        endif()

        add_custom_command(
            OUTPUT "${_out_manifest_hdr}"
            COMMAND "${CMAKE_COMMAND}" -E make_directory "${_out_dir}"
            COMMAND ${_verify_cmd}
            DEPENDS "${_out_lib}" "${_out_cert}" "${_proof_trust_root_abs}"
            COMMENT "Verifying ${ARG_PROOF_TIER} ProofCert and emitting manifest header for '${target_name}'"
            VERBATIM
        )
        list(APPEND _helper_depends "${_out_manifest_hdr}")
    endif()

    set(_helper_target "${target_name}_telos_build")
    add_custom_target("${_helper_target}"
        DEPENDS ${_helper_depends}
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
