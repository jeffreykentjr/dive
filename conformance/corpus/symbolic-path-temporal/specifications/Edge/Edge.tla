---- MODULE Edge ----
EXTENDS Integers
\* What fairness asks of steps at and beyond a bound of 3. N steps reach 0..N.
\* Jump is enabled at 3 only and leaves the bound. Drop is enabled at 4 only.
\* A configuration that ends in a digit limits TLC to the states within that
\* many steps. The one without it is the same question for --path-bound.
VARIABLE x
Init == x = 0
Up == x < 3 /\ x' = x + 1
Down == x = 3 /\ x' = 2
Jump == x = 3 /\ x' = 4
Fall == x = 4 /\ x' = 2
Drop == x = 4 /\ x' = 5
Next == Up \/ Down \/ Jump \/ Fall \/ Drop
Moves == Init /\ [][Next]_x /\ WF_x(Next)
\* The cycle 2, 3 disables Jump again and again: weak fairness allows it,
\* strong fairness does not.
JumpWeak == Moves /\ WF_x(Jump)
JumpStrong == Moves /\ SF_x(Jump)
\* The cycle 2, 3 never enables Drop, so it is fair at bound 3.
DropStrong == Moves /\ SF_x(Drop)
\* Only a cycle through 4 is fair to Jump. At bound 4 it is unfair to Drop
\* under strong fairness and fair under weak fairness.
Both == Moves /\ SF_x(Jump) /\ SF_x(Drop)
DropWeak == Moves /\ SF_x(Jump) /\ WF_x(Drop)
\* Stuttering at 3: Jump alone leads on.
Climb == Init /\ [][Up \/ Jump]_x /\ WF_x(Up)
Stop == Climb
Go == Climb /\ WF_x(Jump)
Four == <>(x = 4)
Five == <>(x = 5)
Upto3 == x <= 3
Upto4 == x <= 4
====
