---- MODULE Within ----
EXTENDS Integers
\* The state space is infinite. N steps reach 0..N, so an UptoN configuration
\* asks TLC the question of --path-bound N. Open and LooseOpen have no limit.
\* The first cycle needs the states up to 3.
VARIABLE x
Init == x = 0
Up == x' = x + 1
Back == x = 3 /\ x' = 1
Next == Up \/ Back
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Loose == Init /\ [][Next]_x
Grows == <>(x = 9)
Upto2 == x <= 2
Upto3 == x <= 3
Upto5 == x <= 5
====
