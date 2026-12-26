# 0183: Lower source numerals to decimal digits

- **Status:** accepted
- **Date:** 2026-12-26

## Context

The TLA+ lexer accepts binary, octal and hexadecimal literals. Core and
symbolic consumers expect decimal digits. Passing the source token through
unchanged can make a true assumption fail (#2391).

## Decision

Add the existing workspace dependency `num-bigint` to `dive-ir`. Convert
base-prefixed natural numbers to exact decimal digits during lowering.
Keep the source token and its location available through the IR origin.

## Consequences

All backends read the same value. Integer range policy stays with model
binding and evaluation. The configuration reader is unchanged.
