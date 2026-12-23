---- MODULE PartialOperator ----
EXTENDS Integers, Sequences
VARIABLE
  \* @type: Int;
  x

\* Head of an empty sequence is not an error in Apalache.
\* @type: () => Seq(Int);
Empty == <<>>
Init == x = 0
Next == x' = Head(Empty)
Inv == x >= 0 \/ x < 0
====
