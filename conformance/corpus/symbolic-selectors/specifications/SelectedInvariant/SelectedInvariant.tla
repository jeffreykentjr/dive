---- MODULE SelectedInvariant ----
\* Parts of a definition checked on their own, by position and by label, and
\* a part of an action used as a step.
EXTENDS Naturals
VARIABLES x, y
Inv == /\ x \in 0..3 /\ y \in 0..3
       /\ low :: (x + y < 6)
       /\ \A i \in 0..3 : x = i => y <= i + 1
First == Inv!1
Low == Inv!low
Third == Inv!3
Nested == Inv!1!2
Broken == Inv!3 /\ Inv!low /\ x # 3
Init == x = 0 /\ y = 0
Move == \/ x < 3 /\ x' = x + 1 /\ y' = y
        \/ y <= x /\ x + y < 4 /\ y' = y + 1 /\ x' = x
Next == Move!1 \/ (Move!2 /\ ENABLED Move!2)
Bounded == x + y < 4 \/ ~ENABLED Move!2
====
