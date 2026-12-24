---- MODULE SeqOk ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE s
Init == s = <<>>
Next == Len(s) < 3 /\ s' = Append(s, Len(s))
Inv == s # <<0, 1, 2>>
====
