---- MODULE FunctionTupleElementBroken ----
EXTENDS Integers
CONSTANT n
VARIABLE x
Row == [i \in 1..n |-> x]
Grid == [i \in 1..n |-> [j \in 1..n |-> x]]
Init == x = 0
Next == x' = 1 - x
TypeOK == x \in 0..1
Inv ==
  {Row} \subseteq {<<0, 0>>, <<0, 1>>}
====
