---- MODULE IsFiniteViolation ----
EXTENDS Integers, FiniteSets
(* The mutant: the invariant fails in the third state. *)
VARIABLES x, s
TypeOK == x \in 0..2 /\ s \in SUBSET (0..1)
Init == x = 0 /\ s = {}
Next == /\ x < 2
        /\ x' = x + 1
        /\ s' = s \cup {x}
        /\ IsFiniteSet(s')
Inv == ~IsFiniteSet(s) \/ x < 2
====
