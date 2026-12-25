---- MODULE ExceptOutside ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE f
Init == f = <<0>>
Next == f' = [f EXCEPT ![5] = 1 \div 0]
Inv == f = <<0>>
====
