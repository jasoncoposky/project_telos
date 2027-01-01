# TelosConfig.cmake — CMake integration for Telos 1.0.0 GA
#
# Provides:
#   TELOS_EXECUTABLE                 Path to the `telos` compiler/workspace CLI
#   TELOS_STDLIB_DIR                 Path to the bundled verified Telos stdlib
#   Telos::telos                     Imported executable target for `telos`
#   telos_add_workspace_library(...) Build a Telos workspace as a static (.a) or shared (.so) C-ABI library
#   telos_add_workspace_executable(...) Build a Telos workspace into a standalone native executable
#   telos_add_modelcheck_test(...)   Register a Specular TLA+ modelcheck test (via TelosModelcheck.cmake)

include(CMakeParseArguments)

get_filename_component(_TELOS_CONFIG_DIR "${CMAKE_CURRENT_LIST_FILE}" DIRECTORY)

if(DEFINED TELOS_EXECUTABLE AND (NOT EXISTS "${TELOS_EXECUTABLE}" OR IS_DIRECTORY "${TELOS_EXECUTABLE}"))
    unset(TELOS_EXECUTABLE CACHE)
    unset(TELOS_EXECUTABLE)
endif()

if(NOT DEFINED TELOS_EXECUTABLE OR NOT EXISTS "${TELOS_EXECUTABLE}" OR IS_DIRECTORY "${TELOS_EXECUTABLE}")
    find_program(TELOS_EXECUTABLE
        NAMES telos
        HINTS
            "${_TELOS_CONFIG_DIR}"
            "${_TELOS_CONFIG_DIR}/../../../bin"
            "${_TELOS_CONFIG_DIR}/../../../../bin"
            "${_TELOS_CONFIG_DIR}/../build"
            "${_TELOS_CONFIG_DIR}/../build-ninja"
            "${_TELOS_CONFIG_DIR}/../build-debug"
            "${_TELOS_CONFIG_DIR}/../bin"
    )
endif()

if(NOT DEFINED TELOS_STDLIB_DIR OR NOT EXISTS "${TELOS_STDLIB_DIR}")
    if(EXISTS "${_TELOS_CONFIG_DIR}/../../../share/telos/stdlib/telos.workspace.json")
        get_filename_component(TELOS_STDLIB_DIR "${_TELOS_CONFIG_DIR}/../../../share/telos/stdlib" ABSOLUTE)
    elseif(EXISTS "${_TELOS_CONFIG_DIR}/../../../../share/telos/stdlib/telos.workspace.json")
        get_filename_component(TELOS_STDLIB_DIR "${_TELOS_CONFIG_DIR}/../../../../share/telos/stdlib" ABSOLUTE)
    elseif(EXISTS "${_TELOS_CONFIG_DIR}/../stdlib/telos.workspace.json")
        get_filename_component(TELOS_STDLIB_DIR "${_TELOS_CONFIG_DIR}/../stdlib" ABSOLUTE)
    endif()
endif()

if(NOT TELOS_EXECUTABLE OR NOT EXISTS "${TELOS_EXECUTABLE}" OR IS_DIRECTORY "${TELOS_EXECUTABLE}")
    set(Telos_FOUND FALSE)
    if(Telos_FIND_REQUIRED)
        message(FATAL_ERROR "Telos compiler executable (`telos`) not found. Set -DTELOS_EXECUTABLE=/path/to/telos.")
    endif()
    return()
endif()

set(Telos_FOUND TRUE)
set(TELOS_VERSION "1.0.0")

if(NOT TARGET Telos::telos)
    add_executable(Telos::telos IMPORTED GLOBAL)
    set_target_properties(Telos::telos PROPERTIES
        IMPORTED_LOCATION "${TELOS_EXECUTABLE}"
    )
endif()

# telos_add_workspace_library(<target>
#     WORKSPACE <dir>
#     [OUTPUT_DIR <dir>]
#     [OPT_LEVEL 0|1|2|3]
#     [SHARED]
#     [ALLOW_UNKEYED]
#     [LIBS <lib1> ...]
#     [LIB_DIRS <dir1> ...]
#     [PKG_CONFIG <pkg1> ...]
#     [EXTRA_OBJS <obj1> ...]
#     [SOURCES <file1.telos> ...]
# )
function(telos_add_workspace_library TARGET_NAME)
    set(options SHARED ALLOW_UNKEYED)
    set(oneValueArgs WORKSPACE OUTPUT_DIR OPT_LEVEL)
    set(multiValueArgs LIBS LIB_DIRS PKG_CONFIG EXTRA_OBJS SOURCES)
    cmake_parse_arguments(ARG "${options}" "${oneValueArgs}" "${multiValueArgs}" ${ARGN})

    if(NOT ARG_WORKSPACE)
        message(FATAL_ERROR "telos_add_workspace_library(${TARGET_NAME}): WORKSPACE is required")
    endif()
    if(NOT ARG_OUTPUT_DIR)
        set(ARG_OUTPUT_DIR "${CMAKE_CURRENT_BINARY_DIR}/telos_${TARGET_NAME}")
    endif()
    if(NOT DEFINED ARG_OPT_LEVEL)
        set(ARG_OPT_LEVEL 2)
    endif()

    file(MAKE_DIRECTORY "${ARG_OUTPUT_DIR}")

    if(ARG_SHARED)
        set(_OUT_LIB "${ARG_OUTPUT_DIR}/lib${TARGET_NAME}.so")
        set(_EMIT_FLAG "--emit-shared" "${_OUT_LIB}")
        set(_IMPORT_TYPE SHARED)
    else()
        set(_OUT_LIB "${ARG_OUTPUT_DIR}/lib${TARGET_NAME}.a")
        set(_EMIT_FLAG "--emit-archive" "${_OUT_LIB}")
        set(_IMPORT_TYPE STATIC)
    endif()
    set(_OUT_HDR "${ARG_OUTPUT_DIR}/${TARGET_NAME}.h")

    set(_TELOS_CMD
        "${TELOS_EXECUTABLE}" ws build
        --dir "${ARG_WORKSPACE}"
        ${_EMIT_FLAG}
        --emit-header "${_OUT_HDR}"
        "-O${ARG_OPT_LEVEL}"
    )
    if(ARG_ALLOW_UNKEYED)
        # Note: ws build resolves workspace keys automatically; retained as a no-op option for compatibility.
    endif()
    foreach(_d IN LISTS ARG_LIB_DIRS)
        list(APPEND _TELOS_CMD -L "${_d}")
    endforeach()
    foreach(_l IN LISTS ARG_LIBS)
        list(APPEND _TELOS_CMD -l "${_l}")
    endforeach()
    foreach(_p IN LISTS ARG_PKG_CONFIG)
        list(APPEND _TELOS_CMD --pkg-config "${_p}")
    endforeach()
    foreach(_o IN LISTS ARG_EXTRA_OBJS)
        list(APPEND _TELOS_CMD --link-obj "${_o}")
    endforeach()

    if(NOT ARG_SOURCES)
        file(GLOB_RECURSE ARG_SOURCES CONFIGURE_DEPENDS
            "${ARG_WORKSPACE}/*.telos"
            "${ARG_WORKSPACE}/telos.workspace.json"
        )
    endif()

    add_custom_command(
        OUTPUT "${_OUT_LIB}" "${_OUT_HDR}"
        COMMAND ${_TELOS_CMD}
        DEPENDS ${ARG_SOURCES}
        COMMENT "Building Z3-verified Telos workspace library ${TARGET_NAME}"
        VERBATIM
    )

    add_custom_target("${TARGET_NAME}_telos_build" DEPENDS "${_OUT_LIB}" "${_OUT_HDR}")
    add_library("${TARGET_NAME}" ${_IMPORT_TYPE} IMPORTED GLOBAL)
    set_target_properties("${TARGET_NAME}" PROPERTIES
        IMPORTED_LOCATION "${_OUT_LIB}"
        INTERFACE_INCLUDE_DIRECTORIES "${ARG_OUTPUT_DIR}"
    )
    add_dependencies("${TARGET_NAME}" "${TARGET_NAME}_telos_build")
endfunction()

# telos_add_workspace_executable(<target>
#     WORKSPACE <dir>
#     [OUTPUT <path>]
#     [OPT_LEVEL 0|1|2|3]
#     [ALLOW_UNKEYED]
#     [LIBS <lib1> ...]
#     [LIB_DIRS <dir1> ...]
#     [PKG_CONFIG <pkg1> ...]
#     [EXTRA_OBJS <obj1> ...]
#     [SOURCES <file1.telos> ...]
# )
function(telos_add_workspace_executable TARGET_NAME)
    set(options ALLOW_UNKEYED)
    set(oneValueArgs WORKSPACE OUTPUT OPT_LEVEL)
    set(multiValueArgs LIBS LIB_DIRS PKG_CONFIG EXTRA_OBJS SOURCES)
    cmake_parse_arguments(ARG "${options}" "${oneValueArgs}" "${multiValueArgs}" ${ARGN})

    if(NOT ARG_WORKSPACE)
        message(FATAL_ERROR "telos_add_workspace_executable(${TARGET_NAME}): WORKSPACE is required")
    endif()
    if(NOT ARG_OUTPUT)
        set(ARG_OUTPUT "${CMAKE_CURRENT_BINARY_DIR}/${TARGET_NAME}")
    endif()
    if(NOT DEFINED ARG_OPT_LEVEL)
        set(ARG_OPT_LEVEL 2)
    endif()

    set(_TELOS_CMD
        "${TELOS_EXECUTABLE}" ws build
        --dir "${ARG_WORKSPACE}"
        --emit-exe "${ARG_OUTPUT}"
        "-O${ARG_OPT_LEVEL}"
    )
    if(ARG_ALLOW_UNKEYED)
        # Note: ws build resolves workspace keys automatically; retained as a no-op option for compatibility.
    endif()
    foreach(_d IN LISTS ARG_LIB_DIRS)
        list(APPEND _TELOS_CMD -L "${_d}")
    endforeach()
    foreach(_l IN LISTS ARG_LIBS)
        list(APPEND _TELOS_CMD -l "${_l}")
    endforeach()
    foreach(_p IN LISTS ARG_PKG_CONFIG)
        list(APPEND _TELOS_CMD --pkg-config "${_p}")
    endforeach()
    foreach(_o IN LISTS ARG_EXTRA_OBJS)
        list(APPEND _TELOS_CMD --link-obj "${_o}")
    endforeach()

    if(NOT ARG_SOURCES)
        file(GLOB_RECURSE ARG_SOURCES CONFIGURE_DEPENDS
            "${ARG_WORKSPACE}/*.telos"
            "${ARG_WORKSPACE}/telos.workspace.json"
        )
    endif()

    add_custom_command(
        OUTPUT "${ARG_OUTPUT}"
        COMMAND ${_TELOS_CMD}
        DEPENDS ${ARG_SOURCES}
        COMMENT "Building Z3-verified Telos workspace executable ${TARGET_NAME}"
        VERBATIM
    )

    add_custom_target("${TARGET_NAME}" ALL DEPENDS "${ARG_OUTPUT}")
endfunction()

if(EXISTS "${CMAKE_CURRENT_LIST_DIR}/TelosModelcheck.cmake")
    include("${CMAKE_CURRENT_LIST_DIR}/TelosModelcheck.cmake")
endif()
