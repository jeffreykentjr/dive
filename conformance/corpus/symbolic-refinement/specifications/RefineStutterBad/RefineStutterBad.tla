---- MODULE RefineStutterBad ----
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == x < 3 /\ x' = x + 1 /\ y' = IF x = 2 THEN 1 ELSE 0
TypeOK == x \in 0..3 /\ y \in 0..1
A == INSTANCE AbsStutter WITH u <- x, w <- y
ASpec == A!ASpec
====
