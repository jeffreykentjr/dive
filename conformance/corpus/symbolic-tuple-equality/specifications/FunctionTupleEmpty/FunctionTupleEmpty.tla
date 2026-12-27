---- MODULE FunctionTupleEmpty ----
EXTENDS Integers
CONSTANT n
VARIABLE x
Row == [i \in 1..n |-> x]
Grid == [i \in 1..n |-> [j \in 1..n |-> x]]
Init == x = 0
Next == x' = 1 - x
TypeOK == x \in 0..1
Inv ==
  /\ [i \in 1..n |-> 0] = <<>>
  /\ Row # <<x>>
  /\ Row \in {<<>>, <<0>>}
  /\ Row \notin {<<0>>, <<1, 1>>}
  /\ {Row} = {<<>>}
  /\ Grid = <<>>
====
