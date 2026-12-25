---- MODULE ChooseArm ----
EXTENDS Integers
VARIABLES x
Init == x = 0
Next == ((CHOOSE b \in BOOLEAN : b <=> x = 1) \/ x = 2) /\ x' = (x + 1) % 4
TypeOK == x \in 0..3
====
