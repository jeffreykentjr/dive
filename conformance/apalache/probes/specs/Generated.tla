---- MODULE Generated ----
EXTENDS Integers, Apalache
VARIABLE
  \* @type: Set(Int);
  s

\* The library body of Gen(n) is {}; Apalache reads it as any set of at most n
\* elements, so the invariant is violated there and holds under the body.
Init == s = Gen(2)
Next == UNCHANGED s
Inv == s = {}
====
