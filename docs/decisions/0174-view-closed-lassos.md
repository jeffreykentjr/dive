# 0174: Lassos that close on a VIEW

- **Status:** accepted
- **Date:** 2026-12-13

## Context

With a `VIEW`, the search keeps one state per view value, and temporal
checking runs on those classes (issue #1695). A counterexample found there is
a lasso of class representatives: from the last one, the actual step goes to a
state that has the loop target's view but may differ in the data the view
drops. TLC prints such a loop as going back to the target ("Back to state"),
which is not an actual step, and its trace cannot be replayed. dive's trace
validator had to choose between refusing these words and trusting the
checker's certificate that the classes are exact. Independent validation is
never waived (ADR 0086), so neither will do.

## Decision

A trace document may declare `"closure": "view"`. Its last state is then the
actual successor of the state before it, outside the loop, and `length`
counts the states before it. The validator checks that step like any other,
checks that the successor has the loop target's view, and proves that the loop
repeats forever from it, using only the model and `dive_eval::hidden`:

- each loop state is masked, hiding every scalar part the view does not read;
- each loop step follows from a masked successor that Next and the
  constraints produce without reading hidden data, that matches the actual
  successor, and that agrees with the next loop state (for the last step, the
  loop target) outside its mask;
- every temporal atom the validator evaluates on the loop is decided on the
  masked step and equals its actual truth.

By induction the loop repeats from the successor with the same truth for every
atom, so the property's truth on the lasso, with the last step going to the
successor, is its truth on an actual infinite behavior. The proof is the
validator's own; it does not read the checker's certificate. A word it cannot
prove is `unsupported`, naming the construct that reads the dropped data.

The checker builds such words by lifting the representatives' word to actual
states, choosing at each step a successor in the next class that agrees
with the quotient edge's own step on every action atom. It writes
`"closure": "concrete"` when the loop happens to close on the target itself.

## Consequences

Core reports liveness violations under a certified `VIEW` with TLC's verdict,
counts and property names, and with a counterexample that replays. Readers
that do not know the `view` closure refuse the document, as they refuse other
unknown closures. TLC's own traces under a `VIEW` keep their unchecked loop
step. A `VIEW` whose classes are not exact is still refused before any word
is built; checking those on the full graph is separate work.
