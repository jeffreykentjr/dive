---- MODULE DivNegativeDivisor ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == 7 \div (x - 3) = (IF x = 0 THEN -3 ELSE IF x = 1 THEN -4 ELSE -7) /\ (x = 0 => (x - 1) \div 2 = 0)
====
