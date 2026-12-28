---- MODULE ModelInteger ----
\* A model value is in neither Int nor Nat.
EXTENDS Integers
CONSTANT NULL
VARIABLE x
Init == x = NULL
Next == \E v \in {-1, 0, 1} : x' = v
Inv == /\ (x \in Int) = (x # NULL)
       /\ (x \in Nat) = (x # NULL /\ x # -1)
       /\ x = NULL => x \notin Int /\ x \notin Nat
       /\ x = NULL => x \notin {n \in Int : n = 1 \div 1}
Spec == Init /\ [][Next]_x
====
