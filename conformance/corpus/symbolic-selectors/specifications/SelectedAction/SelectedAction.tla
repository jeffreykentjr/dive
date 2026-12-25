---- MODULE SelectedAction ----
\* Both selectors name the disjunction. Its two true arms at x = 0
\* generate the same successor twice, just as the inline action does.
EXTENDS Naturals
VARIABLE x
Init == x = 0
B == /\ lbl::(x = 0 \/ x < 2)
     /\ TRUE
Step == x < 2 /\ x' = x + 1
ByLabel == B!lbl /\ Step
ByNumber == B!1 /\ Step
Inv == x < 2
====
