---- MODULE EightDeadlockBad ----
EXTENDS Integers
Size == 90
VARIABLES cell, at
vars == <<cell, at>>
TypeOK == cell \in [1..Size -> 0..3] /\ at \in 1..Size
Init == cell = [i \in 1..Size |-> 0] /\ at \in {Size - 5, Size - 4}
Fill == at < Size /\ cell' = [cell EXCEPT ![at] = 1 + (at % 3)] /\ at' = at + 1
Clear == at = Size /\ cell' = [cell EXCEPT ![Size] = (@ + 1) % 4, ![1] = 1 - @] /\ UNCHANGED at
Next == Fill \/ Clear
Spec == Init /\ [][Next]_vars
Empty == cell[Size - 1] = 0
Counted == at < Size => cell[Size] = 0
Early == at < Size - 3
Done == <>(cell[Size] = 3)
Again == []<>(cell[Size] = 0)
Once == [][cell'[Size - 2] >= cell[Size - 2]]_vars
Low == [][cell'[Size] < 3]_vars
Stop == at < Size
Halting == Init /\ [][Fill]_vars
====
