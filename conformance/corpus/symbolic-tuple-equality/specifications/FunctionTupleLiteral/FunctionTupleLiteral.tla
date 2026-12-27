---- MODULE FunctionTupleLiteral ----
EXTENDS Integers
CONSTANT n
VARIABLE x
Row == [i \in 1..n |-> x]
Grid == [i \in 1..n |-> [j \in 1..n |-> x]]
Init == x = 0
Next == x' = 1 - x
TypeOK == x \in 0..1
Inv ==
  /\ [i \in 1..n |-> 0] = <<0, 0>>
  /\ <<x, x>> = Row
  /\ Row # <<0>>
  /\ Row # <<0, 0, 0>>
  /\ Row \in {<<0, 0>>, <<1, 1>>}
  /\ Row \in {<<>>, <<0>>, <<0, 0>>, <<1, 1>>, <<0, 0, 0>>}
  /\ Row \notin {<<0, 1>>, <<1>>}
  /\ <<x, x>> \in {Row}
  /\ {Row} \subseteq {<<0, 0>>, <<1, 1>>}
  /\ {Row} = {<<x, x>>}
  /\ Grid = <<<<x, x>>, <<x, x>>>>
  /\ Grid # <<<<x, x>>, <<x>>>>
  /\ Grid \in {<<<<0, 0>>, <<0, 0>>>>, <<<<1, 1>>, <<1, 1>>>>}
====
