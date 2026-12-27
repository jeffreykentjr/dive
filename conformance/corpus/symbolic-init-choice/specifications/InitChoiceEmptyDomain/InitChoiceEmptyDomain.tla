---- MODULE InitChoiceEmptyDomain ----
EXTENDS Integers
(* There is one function on the empty set, whatever its range. *)
CONSTANT None
VARIABLES vOuter, vInner, vField, vStep
TypeOK == /\ vOuter \in [None -> [a : {1}, f : [{1} -> {0}]]]
          /\ vInner \in [1..2 -> [None -> {}]]
          /\ vField \in [1..2 -> [f : [None -> {5}], s : SUBSET None, b : BOOLEAN]]
          /\ vStep \in 0..1
Init == TypeOK
Next == /\ vStep' = 1 - vStep
        /\ vField' = [vField EXCEPT ![1].b = ~@]
        /\ UNCHANGED <<vOuter, vInner>>
====
