---- MODULE ChooseGuard ----
(* A CHOOSE used as an action guard is one Boolean. It is FALSE at x = 2, so
   every Next below but Always deadlocks there; read as \E it would not. *)
EXTENDS Naturals
VARIABLE x

Guard == CHOOSE b \in BOOLEAN : b <=> x # 2
Step == x' = (x + 1) % 4

Init == x = 0

Plain == (CHOOSE b \in BOOLEAN : b <=> x # 2) /\ Step
Named == Guard /\ Step
InExists == \E i \in {1, 2} : Guard /\ Step
InForall == (\A i \in {1, 2} : CHOOSE b \in BOOLEAN : b <=> x # i + 1) /\ Step
InIf == (IF x < 4 THEN Guard ELSE FALSE) /\ Step
InLet == (LET two == 2 IN CHOOSE b \in BOOLEAN : b <=> x # two) /\ Step
After == Step /\ Guard
InArm == (Guard \/ x = 9) /\ Step
Always == (CHOOSE b \in BOOLEAN : b <=> x < 4) /\ Step

CanStep == ENABLED Plain

TypeInvariant == x \in 0..3
====
