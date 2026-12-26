---- MODULE PartialInit ----
EXTENDS Integers
VARIABLE x
CONSTANT g
f == [i \in 0..1 |-> 1 \div i = 1]
Before == g[1] /\ x = 1
After == x = 1 /\ g[1]
Direct == f[1] /\ x = 1
Test == (g[1] = TRUE) /\ x = 1
Guard(b) == [i \in (IF b THEN 0..1 ELSE Nat) |-> 1 \div i = 1][1]
Finite == Guard(TRUE) /\ x = 1
Infinite == Guard(FALSE) /\ x = 1
LazyUnion == [i \in UNION {0..1} |-> 1 \div i = 1][1] /\ x = 1
EagerUnion == [i \in UNION {{0},{1}} |-> 1 \div i = 1][1] /\ x = 1
Next == UNCHANGED x
====
