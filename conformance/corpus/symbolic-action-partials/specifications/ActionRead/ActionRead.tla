---- MODULE ActionRead ----
EXTENDS Integers
VARIABLE x
TypeOK == x \in 0..1
Init == x = 0
Disabled == x = 1 /\ x' = 0
Flip == x' = 1-x
Beyond == x' = 2
Stay == x = 0
First == x = 0
Divide == 1 \div x' = 1
DivideOne == 1 \div (x'-1) = 0
DivideTwo == 1 \div (x'-2) = 0
Inside == x' < 2
Never == FALSE
====
