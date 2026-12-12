cmake_minimum_required(VERSION 3.20)
project(nlisp VERSION 0.1.0 LANGUAGES C)

set(CMAKE_C_STANDARD 17)
set(CMAKE_C_STANDARD_REQUIRED ON)
set(CMAKE_C_EXTENSIONS OFF)

add_library(nlisp_core STATIC src/nlisp.c)
target_include_directories(nlisp_core PUBLIC include)
target_compile_definitions(nlisp_core PRIVATE _CRT_SECURE_NO_WARNINGS)

if(MSVC)
  target_compile_options(nlisp_core PRIVATE /W4 /WX /permissive- /fp:strict)
else()
  target_compile_options(nlisp_core PRIVATE -Wall -Wextra -Wpedantic -Werror -frounding-math)
endif()

add_executable(nlisp src/main.c)
target_link_libraries(nlisp PRIVATE nlisp_core)
find_path(GMP_INCLUDE_DIR gmp.h REQUIRED)
# MinGW distributions normally prefer libgmp.dll.a, which leaves the CLI
# dependent on a DLL in the compiler's bin directory. Ship a standalone CLI.
option(NLISP_STATIC_GMP "Link the static GMP library" ${MINGW})
if(NLISP_STATIC_GMP)
  set(_nlisp_library_suffixes ${CMAKE_FIND_LIBRARY_SUFFIXES})
  if(MSVC)
    set(CMAKE_FIND_LIBRARY_SUFFIXES .lib)
  else()
    set(CMAKE_FIND_LIBRARY_SUFFIXES .a)
  endif()
  find_library(GMP_STATIC_LIBRARY NAMES gmp REQUIRED)
  set(CMAKE_FIND_LIBRARY_SUFFIXES ${_nlisp_library_suffixes})
  set(GMP_LIBRARY ${GMP_STATIC_LIBRARY})
else()
  find_library(GMP_LIBRARY NAMES gmp REQUIRED)
endif()
target_include_directories(nlisp_core PRIVATE ${GMP_INCLUDE_DIR})
target_link_libraries(nlisp_core PUBLIC ${GMP_LIBRARY})
if(MINGW AND NLISP_STATIC_GMP)
  target_link_options(nlisp PRIVATE -static-libgcc)
endif()
if(NOT MSVC)
  target_link_libraries(nlisp_core PUBLIC m)
endif()

include(CTest)
if(BUILD_TESTING)
  find_package(Python3 COMPONENTS Interpreter)
  if(Python3_Interpreter_FOUND)
    add_test(NAME builtins_run COMMAND ${Python3_EXECUTABLE}
      ${CMAKE_CURRENT_SOURCE_DIR}/tests/builtins.py $<TARGET_FILE:nlisp>)
    add_test(NAME syntax_run COMMAND ${Python3_EXECUTABLE}
      ${CMAKE_CURRENT_SOURCE_DIR}/tests/syntax.py $<TARGET_FILE:nlisp>)
    add_test(NAME global_initialization COMMAND ${Python3_EXECUTABLE}
      ${CMAKE_CURRENT_SOURCE_DIR}/tests/global_initialization.py $<TARGET_FILE:nlisp>)
    add_test(NAME independent_certificate COMMAND ${Python3_EXECUTABLE}
      ${CMAKE_CURRENT_SOURCE_DIR}/tests/independent_certificate.py)
    add_test(NAME benchmark_certificate_metrics COMMAND ${Python3_EXECUTABLE}
      ${CMAKE_CURRENT_SOURCE_DIR}/tests/benchmark_certificates.py)
    find_program(NLISP_LAKE lake HINTS ${CMAKE_CURRENT_SOURCE_DIR}/.tools/lean-4.8.0/bin
      ${CMAKE_CURRENT_SOURCE_DIR}/.tools/elan-home/bin)
    if(NLISP_LAKE)
      add_test(NAME lean_build COMMAND ${NLISP_LAKE} build)
      set_tests_properties(lean_build PROPERTIES
        WORKING_DIRECTORY ${CMAKE_CURRENT_SOURCE_DIR} FIXTURES_SETUP lean_library)
      add_test(NAME lean_bridge COMMAND ${Python3_EXECUTABLE}
        ${CMAKE_CURRENT_SOURCE_DIR}/tests/lean_bridge.py $<TARGET_FILE:nlisp> ${NLISP_LAKE})
      add_test(NAME macro_termination COMMAND ${Python3_EXECUTABLE}
        ${CMAKE_CURRENT_SOURCE_DIR}/tests/macro_termination.py $<TARGET_FILE:nlisp> ${NLISP_LAKE})
      add_test(NAME macro_reference_bridge COMMAND ${Python3_EXECUTABLE}
        ${CMAKE_CURRENT_SOURCE_DIR}/tools/macro_reference_bridge.py
        $<TARGET_FILE:nlisp> ${CMAKE_CURRENT_SOURCE_DIR}/examples/recursive_expansion.nlisp
        --lake ${NLISP_LAKE})
      add_test(NAME macro_reference_bridge_diagnostics COMMAND ${Python3_EXECUTABLE}
        ${CMAKE_CURRENT_SOURCE_DIR}/tests/macro_reference_bridge.py
        $<TARGET_FILE:nlisp> ${NLISP_LAKE})
      add_test(NAME source_reader COMMAND ${Python3_EXECUTABLE}
        ${CMAKE_CURRENT_SOURCE_DIR}/tests/source_reader.py $<TARGET_FILE:nlisp> ${NLISP_LAKE})
      add_test(NAME poly_bridge COMMAND ${Python3_EXECUTABLE}
        ${CMAKE_CURRENT_SOURCE_DIR}/tests/poly_bridge.py $<TARGET_FILE:nlisp> ${NLISP_LAKE})
      set_tests_properties(lean_bridge macro_termination macro_reference_bridge macro_reference_bridge_diagnostics source_reader poly_bridge PROPERTIES
        FIXTURES_REQUIRED lean_library)
      # Poly bridge verifies three independent examples in both generated and
      # replay-only modes; each example can require several minutes of Lean
      # checking on memory-constrained hosts.
      set_tests_properties(poly_bridge PROPERTIES TIMEOUT 3600)
      set_tests_properties(builtins_run syntax_run global_initialization independent_certificate
        benchmark_certificate_metrics
        lean_bridge macro_termination macro_reference_bridge source_reader poly_bridge PROPERTIES
        ENVIRONMENT "PYTHONUTF8=1")
      foreach(model SurfaceIR Erasure ErasureMagnitude EvaluatorCorrectness ErasureExecution SurfaceChecker ExpansionLowering NameLowering TypeArguments PolymorphicSafety GlobalIR CheckerCompleteness MacroContractPreservation)
        add_test(NAME lean_${model} COMMAND ${NLISP_LAKE} env lean tests/${model}.lean)
        set_tests_properties(lean_${model} PROPERTIES
          WORKING_DIRECTORY ${CMAKE_CURRENT_SOURCE_DIR} FIXTURES_REQUIRED lean_library)
      endforeach()
      add_test(NAME lean_proof_sharing_abstraction COMMAND ${NLISP_LAKE} env lean
        tests/ProofSharing/Abstraction.lean)
      set_tests_properties(lean_proof_sharing_abstraction PROPERTIES
        WORKING_DIRECTORY ${CMAKE_CURRENT_SOURCE_DIR} FIXTURES_REQUIRED lean_library)
      add_test(NAME lean_proof_sharing_interface_size COMMAND ${NLISP_LAKE} env lean
        tests/ProofSharing/InterfaceSize.lean)
      set_tests_properties(lean_proof_sharing_interface_size PROPERTIES
        WORKING_DIRECTORY ${CMAKE_CURRENT_SOURCE_DIR} FIXTURES_REQUIRED lean_library)
      add_test(NAME lean_proof_sharing_instantiation_size COMMAND ${NLISP_LAKE} env lean
        tests/ProofSharing/InstantiationSize.lean)
      set_tests_properties(lean_proof_sharing_instantiation_size PROPERTIES
        WORKING_DIRECTORY ${CMAKE_CURRENT_SOURCE_DIR} FIXTURES_REQUIRED lean_library)
      add_test(NAME lean_proof_sharing_reuse_certificate_size COMMAND ${NLISP_LAKE} env lean
        tests/ProofSharing/ReuseCertificateSize.lean)
      set_tests_properties(lean_proof_sharing_reuse_certificate_size PROPERTIES
        WORKING_DIRECTORY ${CMAKE_CURRENT_SOURCE_DIR} FIXTURES_REQUIRED lean_library)
      add_test(NAME lean_proof_sharing_typed_reader_paths COMMAND ${NLISP_LAKE} env lean
        tests/ProofSharing/TypedReaderPaths.lean)
      set_tests_properties(lean_proof_sharing_typed_reader_paths PROPERTIES
        WORKING_DIRECTORY ${CMAKE_CURRENT_SOURCE_DIR} FIXTURES_REQUIRED lean_library)
      add_test(NAME lean_proof_sharing_type_reader_agreement COMMAND ${NLISP_LAKE} env lean
        tests/ProofSharing/TypeReaderAgreement.lean)
      set_tests_properties(lean_proof_sharing_type_reader_agreement PROPERTIES
        WORKING_DIRECTORY ${CMAKE_CURRENT_SOURCE_DIR} FIXTURES_REQUIRED lean_library)
      add_test(NAME lean_proof_sharing_necessity COMMAND ${NLISP_LAKE} env lean
        tests/ProofSharing/Necessity.lean)
      set_tests_properties(lean_proof_sharing_necessity PROPERTIES
        WORKING_DIRECTORY ${CMAKE_CURRENT_SOURCE_DIR} FIXTURES_REQUIRED lean_library)
      add_test(NAME lean_proof_sharing_derivation_template COMMAND ${NLISP_LAKE} env lean
        tests/ProofSharing/DerivationTemplate.lean)
      set_tests_properties(lean_proof_sharing_derivation_template PROPERTIES
        WORKING_DIRECTORY ${CMAKE_CURRENT_SOURCE_DIR} FIXTURES_REQUIRED lean_library)
      add_test(NAME lean_proof_sharing_rule_transport COMMAND ${NLISP_LAKE} env lean
        tests/ProofSharing/RuleTransport.lean)
      set_tests_properties(lean_proof_sharing_rule_transport PROPERTIES
        WORKING_DIRECTORY ${CMAKE_CURRENT_SOURCE_DIR} FIXTURES_REQUIRED lean_library)
      add_test(NAME lean_proof_sharing_generated_scope_transport COMMAND ${NLISP_LAKE} env lean
        tests/ProofSharing/GeneratedScopeTransport.lean)
      set_tests_properties(lean_proof_sharing_generated_scope_transport PROPERTIES
        WORKING_DIRECTORY ${CMAKE_CURRENT_SOURCE_DIR} FIXTURES_REQUIRED lean_library)
      add_test(NAME lean_proof_sharing_reference_tree COMMAND ${NLISP_LAKE} env lean
        tests/ProofSharing/ReferenceTree.lean)
      set_tests_properties(lean_proof_sharing_reference_tree PROPERTIES
        WORKING_DIRECTORY ${CMAKE_CURRENT_SOURCE_DIR} FIXTURES_REQUIRED lean_library)
      add_test(NAME lean_proof_sharing_interface_extraction COMMAND ${NLISP_LAKE} env lean
        tests/ProofSharing/InterfaceExtraction.lean)
      set_tests_properties(lean_proof_sharing_interface_extraction PROPERTIES
        WORKING_DIRECTORY ${CMAKE_CURRENT_SOURCE_DIR} FIXTURES_REQUIRED lean_library)
      add_test(NAME lean_proof_sharing_shared_interface_extraction COMMAND ${NLISP_LAKE} env lean
        tests/ProofSharing/SharedInterfaceExtraction.lean)
      set_tests_properties(lean_proof_sharing_shared_interface_extraction PROPERTIES
        WORKING_DIRECTORY ${CMAKE_CURRENT_SOURCE_DIR} FIXTURES_REQUIRED lean_library)
      add_test(NAME lean_proof_sharing_process_shared_certificate COMMAND ${NLISP_LAKE} env lean
        tests/ProofSharing/ProcessSharedDAGCertificate.lean)
      set_tests_properties(lean_proof_sharing_process_shared_certificate PROPERTIES
        WORKING_DIRECTORY ${CMAKE_CURRENT_SOURCE_DIR} FIXTURES_REQUIRED lean_library)
      add_test(NAME lean_proof_sharing_template_footprint COMMAND ${NLISP_LAKE} env lean
        tests/ProofSharing/TemplateFootprint.lean)
      set_tests_properties(lean_proof_sharing_template_footprint PROPERTIES
        WORKING_DIRECTORY ${CMAKE_CURRENT_SOURCE_DIR} FIXTURES_REQUIRED lean_library)
      add_test(NAME lean_proof_sharing_compressed_certificate COMMAND ${NLISP_LAKE} env lean
        tests/ProofSharing/CompressedCertificate.lean)
      set_tests_properties(lean_proof_sharing_compressed_certificate PROPERTIES
        WORKING_DIRECTORY ${CMAKE_CURRENT_SOURCE_DIR} FIXTURES_REQUIRED lean_library)
      add_test(NAME lean_proof_sharing_shared_dag COMMAND ${NLISP_LAKE} env lean
        tests/ProofSharing/SharedDAG.lean)
      set_tests_properties(lean_proof_sharing_shared_dag PROPERTIES
        WORKING_DIRECTORY ${CMAKE_CURRENT_SOURCE_DIR} FIXTURES_REQUIRED lean_library)
      add_test(NAME lean_proof_sharing_certificate_size COMMAND ${NLISP_LAKE} env lean
        tests/ProofSharing/CertificateSize.lean)
      set_tests_properties(lean_proof_sharing_certificate_size PROPERTIES
        WORKING_DIRECTORY ${CMAKE_CURRENT_SOURCE_DIR} FIXTURES_REQUIRED lean_library)
      add_test(NAME lean_proof_sharing_shared_dag_cost COMMAND ${NLISP_LAKE} env lean
        tests/ProofSharing/SharedDAGCost.lean)
      set_tests_properties(lean_proof_sharing_shared_dag_cost PROPERTIES
        WORKING_DIRECTORY ${CMAKE_CURRENT_SOURCE_DIR} FIXTURES_REQUIRED lean_library)
      add_test(NAME lean_proof_sharing_families COMMAND ${NLISP_LAKE} env lean
        tests/ProofSharing/SharingFamilies.lean)
      set_tests_properties(lean_proof_sharing_families PROPERTIES
        WORKING_DIRECTORY ${CMAKE_CURRENT_SOURCE_DIR} FIXTURES_REQUIRED lean_library)
      add_test(NAME lean_proof_sharing_terminating_family COMMAND ${NLISP_LAKE} env lean
        tests/ProofSharing/TerminatingFamily.lean)
      set_tests_properties(lean_proof_sharing_terminating_family PROPERTIES
        WORKING_DIRECTORY ${CMAKE_CURRENT_SOURCE_DIR} FIXTURES_REQUIRED lean_library)
      add_test(NAME lean_proof_sharing_generated_binder_family COMMAND ${NLISP_LAKE} env lean
        tests/ProofSharing/GeneratedBinderFamily.lean)
      set_tests_properties(lean_proof_sharing_generated_binder_family PROPERTIES
        WORKING_DIRECTORY ${CMAKE_CURRENT_SOURCE_DIR} FIXTURES_REQUIRED lean_library)
      add_test(NAME lean_proof_sharing_parametric_generated_binder_family COMMAND ${NLISP_LAKE} env lean
        tests/ProofSharing/ParametricGeneratedBinderFamily.lean)
      set_tests_properties(lean_proof_sharing_parametric_generated_binder_family PROPERTIES
        WORKING_DIRECTORY ${CMAKE_CURRENT_SOURCE_DIR} FIXTURES_REQUIRED lean_library)
      add_test(NAME lean_proof_sharing_generated_family_code COMMAND ${NLISP_LAKE} env lean
        tests/ProofSharing/GeneratedFamilyCode.lean)
      set_tests_properties(lean_proof_sharing_generated_family_code PROPERTIES
        WORKING_DIRECTORY ${CMAKE_CURRENT_SOURCE_DIR} FIXTURES_REQUIRED lean_library)
      add_test(NAME lean_proof_sharing_generated_family_code_cost COMMAND ${NLISP_LAKE} env lean
        tests/ProofSharing/GeneratedFamilyCodeCost.lean)
      set_tests_properties(lean_proof_sharing_generated_family_code_cost PROPERTIES
        WORKING_DIRECTORY ${CMAKE_CURRENT_SOURCE_DIR} FIXTURES_REQUIRED lean_library)
      add_test(NAME lean_proof_sharing_abstract_copier_transport COMMAND ${NLISP_LAKE} env lean
        tests/ProofSharing/AbstractCopierTransport.lean)
      set_tests_properties(lean_proof_sharing_abstract_copier_transport PROPERTIES
        WORKING_DIRECTORY ${CMAKE_CURRENT_SOURCE_DIR} FIXTURES_REQUIRED lean_library)
      add_test(NAME lean_proof_sharing_generated_dag_cost COMMAND ${NLISP_LAKE} env lean
        tests/ProofSharing/GeneratedDAGCost.lean)
      set_tests_properties(lean_proof_sharing_generated_dag_cost PROPERTIES
        WORKING_DIRECTORY ${CMAKE_CURRENT_SOURCE_DIR} FIXTURES_REQUIRED lean_library)
      add_test(NAME lean_proof_sharing_negative COMMAND ${NLISP_LAKE} env lean
        tests/ProofSharing/Negative.lean)
      set_tests_properties(lean_proof_sharing_negative PROPERTIES
        WORKING_DIRECTORY ${CMAKE_CURRENT_SOURCE_DIR} FIXTURES_REQUIRED lean_library)
    endif()
  endif()
  add_test(NAME factorial_check COMMAND nlisp check ${CMAKE_CURRENT_SOURCE_DIR}/examples/factorial.nlisp)
  add_test(NAME builtins_example COMMAND nlisp run ${CMAKE_CURRENT_SOURCE_DIR}/examples/builtins.nlisp)
  set_tests_properties(builtins_example PROPERTIES PASS_REGULAR_EXPRESSION "42")
  add_test(NAME factorial_run COMMAND nlisp run ${CMAKE_CURRENT_SOURCE_DIR}/examples/factorial.nlisp)
  set_tests_properties(factorial_run PROPERTIES PASS_REGULAR_EXPRESSION "120")

  add_test(NAME list_run COMMAND nlisp run ${CMAKE_CURRENT_SOURCE_DIR}/examples/list_length.nlisp)
  set_tests_properties(list_run PROPERTIES PASS_REGULAR_EXPRESSION "3")

  add_test(NAME option_run COMMAND nlisp run ${CMAKE_CURRENT_SOURCE_DIR}/examples/option.nlisp)
  set_tests_properties(option_run PROPERTIES PASS_REGULAR_EXPRESSION "42")

  add_test(NAME closure_run COMMAND nlisp run ${CMAKE_CURRENT_SOURCE_DIR}/examples/closure.nlisp)
  set_tests_properties(closure_run PROPERTIES PASS_REGULAR_EXPRESSION "42")

  add_test(NAME mutual_recursion_run COMMAND nlisp run ${CMAKE_CURRENT_SOURCE_DIR}/examples/mutual_recursion.nlisp)
  set_tests_properties(mutual_recursion_run PROPERTIES PASS_REGULAR_EXPRESSION "1")

  add_test(NAME reject_type_error COMMAND nlisp check ${CMAKE_CURRENT_SOURCE_DIR}/tests/type_error.nlisp)
  set_tests_properties(reject_type_error PROPERTIES WILL_FAIL TRUE)

  add_test(NAME integer_unbounded COMMAND nlisp run ${CMAKE_CURRENT_SOURCE_DIR}/tests/overflow.nlisp)
  set_tests_properties(integer_unbounded PROPERTIES PASS_REGULAR_EXPRESSION "9223372036854775808")
endif()
