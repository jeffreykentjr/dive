---- MODULE ChooseDefinitionArm ----
EXTENDS Integers
VARIABLES x
Init == x = 0
Pick == (CHOOSE b \in BOOLEAN : b <=> x = 1) \/ x = 2
Next == Pick /\ x' = (x + 1) % 4
TypeOK == x \in 0..3
====
