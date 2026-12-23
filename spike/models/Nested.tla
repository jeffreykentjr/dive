---- MODULE Nested ----
EXTENDS Integers
CONSTANT P
VARIABLES x0, x1
TypeOK == x0 \in P /\ x1 \in BOOLEAN
Init == x0 = (CHOOSE e \in P : TRUE) /\ x1 = TRUE
A0(p) == /\ (\A v1 \in P : (\A v2 \in P : (\E v3 \in P : x1)))
         /\ x0' = (CHOOSE v4 \in P : x1)
         /\ UNCHANGED x1
A1 == /\ x1
      /\ IF x1 => (0..2 \subseteq {1, 2}) THEN x1' = (x1 => x1) ELSE UNCHANGED x1
      /\ UNCHANGED x0
Next == (\E p \in P : A0(p)) \/ A1
Inv == x1 \/ (0 # 0)
====
