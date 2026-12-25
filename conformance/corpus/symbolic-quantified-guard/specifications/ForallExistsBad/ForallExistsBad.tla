---- MODULE ForallExistsBad ----
EXTENDS Integers
VARIABLES x, seen
Calls == 0..2
Init == x = 0 /\ seen \in {0, 2}
Near(c) == LET d == c - x IN d = 0 \/ d = 1
Guard ==
         \A c \in Calls : c < x => \E e \in Calls : e # c /\ Near(e)
Step == Guard /\ x' = (x + 1) % 4 /\ seen' = seen
Flip == x' = x /\ seen' = 2 - seen
Next == Step \/ Flip
TypeOK == x \in 0..3 /\ seen \in 0..2
Small == x < 3
====
