---- MODULE ChooseSpare ----
\* A choice among records whose field has three values, one fewer than its
\* two bits can hold.
EXTENDS Integers, FiniteSets
VARIABLE store
Slot == 1..2
TypeOK == store \in [Slot -> 1..3]
Init == store = [s \in Slot |-> 1]
Next == \E s \in Slot : store[s] < 3 /\ store' = [store EXCEPT ![s] = @ + 1]
Reads == {[key |-> s, val |-> store[s]] : s \in Slot}
First == CHOOSE r \in Reads : TRUE
Listing == CHOOSE f \in [1..Cardinality(Reads) -> Reads] : f[1] # f[2]
Chosen == First = [key |-> 1, val |-> store[1]]
Listed == Listing = <<[key |-> 1, val |-> store[1]], [key |-> 2, val |-> store[2]]>>
====
