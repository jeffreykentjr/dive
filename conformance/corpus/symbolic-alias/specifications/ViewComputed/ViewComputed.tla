---- MODULE ViewComputed ----
EXTENDS Naturals
VARIABLES x, seen
TypeOK == x \in 0..1 /\ seen \in 0..3
Small == seen < 3
Init == x = 0 /\ seen = 0
Next == x' = 1 - x /\ seen' = IF seen < 3 THEN seen + 1 ELSE 0
Parity == <<x % 2, [i \in {1, 2} |-> (x + i) \div 2]>>
====
