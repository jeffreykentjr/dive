---- MODULE CfgWideNegInt ----
EXTENDS Integers
CONSTANT C
VARIABLE x
Init == x = C
Next == x' = x
Exact == x + 9223372036854775809 = 0
====
