---- MODULE ReachedError ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = 1 - x
BadStep == x' = 1 \div (1 - x)
TypeInvariant == x \in 0..1
Initial == 1 \div x > 0
Later == 1 \div (1 - x) > 0
Lookup == <<1>>[x + 1] = 1
Choice == x = 0 \/ (CHOOSE i \in {0} : i = x) = x
Mixed == x = 0 \/ x \in {"s"}
Skipped == x = 1 \/ Later
====
