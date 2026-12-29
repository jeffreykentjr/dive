---- MODULE Injective ----
\* IsInjective of a sequence, of a function on names and of a chosen listing.
EXTENDS Integers, Sequences, FiniteSets, Functions
VARIABLES owner, log
vars == <<owner, log>>
Slot == {"a", "b", "c"}
Listing(S) == CHOOSE f \in [1..Cardinality(S) -> S] : IsInjective(f)
Taken == {owner[s] : s \in Slot}
Init == owner = [s \in Slot |-> 1] /\ log = <<>>
Move == \E s \in Slot, n \in 1..3 :
          /\ n # owner[s]
          /\ owner' = [owner EXCEPT ![s] = n]
          /\ UNCHANGED log
Write == log = <<>> /\ log' = [i \in 1..2 |-> owner[IF i = 1 THEN "a" ELSE "b"]] /\ UNCHANGED owner
Next == Move \/ Write
Spec == Init /\ [][Next]_vars
Owners == IsInjective(owner) <=> Cardinality(Taken) = 3
Logged == IsInjective(log) <=> (log = <<>> \/ log[1] # log[2])
Listed == Len(Listing(Taken)) = Cardinality(Taken) /\ IsInjective(Listing(Taken))
====
