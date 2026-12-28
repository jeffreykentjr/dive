---- MODULE RecursiveInfiniteOutside ----
EXTENDS Integers
(* The recursion on an odd number leaves the naturals. *)
VARIABLE vStep
even[n \in Nat] == IF n <= 0 THEN TRUE ELSE even[n - 2]
TypeOK == vStep \in 0..4
Init == vStep = 0
Next == vStep < 4 /\ vStep' = vStep + 1
Inv == even[vStep]
====
