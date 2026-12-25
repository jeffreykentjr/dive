---- MODULE TwoBase ----
EXTENDS FiniteSets
LOCAL INSTANCE Naturals
Used == Cardinality({v \in 0..4 : v \in Nat})
BA == {2, 3}
BB == {2, 3, 4}
====
