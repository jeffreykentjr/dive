---- MODULE CfgWideInt ----
EXTENDS Integers
CONSTANT C
VARIABLE x
Init == x = C
Next == x' = x
Exact == x = 9007199254740993 /\ x - 1 = 9007199254740992
====
