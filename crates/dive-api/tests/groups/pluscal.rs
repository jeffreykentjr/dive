//! PlusCal translation and source rewriting.
//!
//! One test program for the `tests/*.rs` files listed here; add a new file
//! to the list it belongs to.

#[path = "../acyclic_procedure_checksum.rs"]
mod acyclic_procedure_checksum;
#[path = "../best_effort_checksum.rs"]
mod best_effort_checksum;
#[path = "../../../dive-pluscal/tests/support/bundle.rs"]
mod bundle;
#[path = "../elsif_procedure_checksum.rs"]
mod elsif_procedure_checksum;
#[path = "../multiline.rs"]
mod multiline;
#[path = "../multiple_procedure_checksum.rs"]
mod multiple_procedure_checksum;
#[path = "../nested_procedure_checksum.rs"]
mod nested_procedure_checksum;
#[path = "../pluscal_declaration_order.rs"]
mod pluscal_declaration_order;
#[path = "../pluscal_original_ast.rs"]
mod pluscal_original_ast;
#[path = "../pluscal_original_ast_ownership.rs"]
mod pluscal_original_ast_ownership;
#[path = "../pluscal_publication.rs"]
mod pluscal_publication;
#[path = "../pluscal_remaining_options.rs"]
mod pluscal_remaining_options;
#[path = "../pluscal_source_context.rs"]
mod pluscal_source_context;
#[path = "../procedure_checksum.rs"]
mod procedure_checksum;
#[path = "../process_procedure_checksum.rs"]
mod process_procedure_checksum;
#[path = "../recursive_procedure_checksum.rs"]
mod recursive_procedure_checksum;
#[path = "../rewrite.rs"]
mod rewrite;
#[path = "../source_coverage.rs"]
mod source_coverage;
#[path = "../translation.rs"]
mod translation;
