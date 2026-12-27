---- MODULE SampleConstraint ----
\* A constraint stops the search at a state but does not hide the state.
\* Except for Fork and the models of Split and Leave, each has a single path.
EXTENDS Integers
VARIABLE x
TypeOK == x \in 0..4
Init == x = 0
Outside == x = 3
Next == x < 4 /\ x' = x + 1
\* The excluded state x = 3 has no successor.
Stop == x < 3 /\ x' = x + 1
\* A step to 4 is always possible and always excluded.
Fork == x < 3 /\ x' \in {x + 1, 4}
Below == x < 3
Inside == x < 4
Within == x' < 3
\* Fails only at x = 4, past the excluded state.
Unreached == x < 4
NotThree == x # 3
Steps == [][x' < 3]_x
\* Has no value at the excluded state x = 3.
Defined == IF x = 3 THEN 1 \div 0 = 1 ELSE TRUE
\* From x = 1, to a state where some constraints below have no value or to 3.
One == x = 1
Split == x = 1 /\ x' \in {0, 3}
Leave == x = 1 /\ x' \in {3, 4}
\* No value at 0, and FALSE at 3 and 4.
Low == IF x = 0 THEN 1 \div 0 = 1 ELSE x < 3
LowStep == IF x' = 0 THEN 1 \div 0 = 1 ELSE x' < 3
\* No value at 0. Taking the quotient as FALSE there would give TRUE.
Negated == ~(6 \div x = 5)
NotZero == x # 0
Positive == x' > 0
\* No value on a step to a state that Low excludes.
High == IF x' > 2 THEN 1 \div 0 = 1 ELSE TRUE
====
