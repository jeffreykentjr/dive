---- MODULE IsFinite ----
EXTENDS Integers, FiniteSets
(* Every set of the state is finite; Nat, Int and STRING are not. *)
VARIABLES x, s
TypeOK == x \in 0..2 /\ s \in SUBSET (0..1)
Init == x = 0 /\ s = {}
Next == /\ x < 2
        /\ x' = x + 1
        /\ s' = s \cup {x}
        /\ IsFiniteSet(s')
Inv == /\ IsFiniteSet(s)
       /\ IsFiniteSet({y \in s : y > 0})
       /\ IsFiniteSet(SUBSET s)
       /\ IsFiniteSet([s -> BOOLEAN])
       /\ IsFiniteSet(<<x, x>>)
       /\ IsFiniteSet([a |-> x])
       /\ ~IsFiniteSet(Nat)
       /\ ~IsFiniteSet(Int)
       /\ ~IsFiniteSet(STRING)
====
