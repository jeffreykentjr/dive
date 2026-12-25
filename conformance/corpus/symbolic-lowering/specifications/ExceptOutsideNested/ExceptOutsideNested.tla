---- MODULE ExceptOutsideNested ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE f
Init == f = <<<<0>>>>
Next == f' = [f EXCEPT ![5][1] = @ + 1]
Inv == f = <<<<0>>>>
====
