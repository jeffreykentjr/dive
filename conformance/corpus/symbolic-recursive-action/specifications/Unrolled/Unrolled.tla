---- MODULE Unrolled ----
(* The argument of Later depends on the state, and TypeOK gives no layout,  *)
(* so the layout of x grows from the reached values {0, 1, 2}. Its two bits *)
(* have a code that no state takes.                                         *)
EXTENDS Integers
CONSTANT P
VARIABLES x, pf
vars == <<x, pf>>

TypeOK == x \in 0..3 /\ pf \in [P -> 0..2] /\ TRUE

RECURSIVE Fill(_)
Fill(k) == k > 0 /\ ((pf' = [q \in P |-> x % 3] /\ x' = k % 4) \/ Fill(k - 1))

RECURSIVE Later(_)
Later(k) ==
  IF k = 0
  THEN x < 2 /\ x' = 1 /\ UNCHANGED pf
  ELSE (pf = [q \in P |-> 0] /\ x' = 3 - x /\ UNCHANGED pf) \/ Later(k - 1)

Init == (x = 0 \/ x = 2) /\ \E t \in P : pf = [q \in P |-> IF q = t THEN 1 ELSE 0]
Next == Fill(2) \/ Later(3 - x)
Spec == Init /\ [][Next]_vars
====
