---- MODULE NextSets ----
EXTENDS Integers, FiniteSets
(* x' \in a union, intersection, difference, SUBSET or function set. *)
VARIABLES vStep, vOwner, vSet, vFun
Peers == 1..3
TypeOK == /\ vStep \in 0..5
          /\ vOwner \in Peers
          /\ vSet \in SUBSET Peers
          /\ vFun \in [1..2 -> Peers]
Init == vStep = 0 /\ vOwner = 1 /\ vSet = {1} /\ vFun = [i \in 1..2 |-> 1]
Cup == vOwner' \in vSet \cup {2} /\ UNCHANGED <<vSet, vFun>>
Cap == vOwner' \in Peers \cap {2, 3} /\ UNCHANGED <<vSet, vFun>>
Minus == vOwner' \in Peers \ {vOwner} /\ UNCHANGED <<vSet, vFun>>
Subsets == vSet' \in SUBSET (vSet \cup {vOwner}) /\ UNCHANGED <<vOwner, vFun>>
Functions == vFun' \in [1..2 -> vSet] /\ UNCHANGED <<vOwner, vSet>>
Next == /\ vStep < 4
        /\ vStep' = vStep + 1
        /\ (Cup \/ Cap \/ Minus \/ Subsets \/ Functions)
Inv == vOwner \in Peers /\ Cardinality(vSet) <= 3
====
