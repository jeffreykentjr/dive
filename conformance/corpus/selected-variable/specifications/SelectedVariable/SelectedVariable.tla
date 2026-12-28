---- MODULE SelectedVariable ----
EXTENDS Naturals
VARIABLE x
P == <<x, 1>>
Q == P!1
Labeled == it :: x
Pair == <<it :: x, 1>>
Init == x = 0
NextUnchanged == UNCHANGED P!1
NextTuple == UNCHANGED <<P!1>>
NextDefinition == UNCHANGED Q
NextPrimed == P!1' = x
NextPrimedBoth == (P!1)' = P!1
NextAssignedFirst == x' = x /\ UNCHANGED P!1
NextWritten == UNCHANGED x
NextLabeled == UNCHANGED Labeled
NextLabelSelected == UNCHANGED Pair!it
TypeOK == x \in 0..1
====
