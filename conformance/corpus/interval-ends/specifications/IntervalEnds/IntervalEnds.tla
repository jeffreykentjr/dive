---- MODULE IntervalEnds ----
EXTENDS Integers, FiniteSets
CONSTANT C
VARIABLE x
\* Interval membership, Cardinality, equality and subset (issue 1761),
\* with ends TLC represents.
B == 2^20
Init == x \in C..C+2
Next == UNCHANGED x
Inv ==
    /\ x \in C..C+2
    /\ x \notin (C+3)..(C+9)
    /\ B \in 0..B /\ B + 1 \notin 0..B /\ -1 \notin 0..B
    /\ 0 \in (-B)..B /\ -B - 1 \notin (-B)..B
    /\ Cardinality(1..B) = B
    /\ Cardinality(C..C+2) = 3
    /\ Cardinality(B..(B-1)) = 0
    /\ (0..B) = (0..B)
    /\ (0..B) # (0..(B+1))
    /\ (0..B) # (0..5)
    /\ (B..(B-1)) = {}
    /\ (B..(B-1)) = (5..4)
    /\ (C..C+2) = {C, C+1, C+2}
    /\ (C..C+2) # {C, C+2}
    /\ (1..B) \subseteq (0..(B+1))
    /\ ~((0..(B+1)) \subseteq (1..B))
    /\ (B..(B-1)) \subseteq (0..1)
    /\ (0..B) \subseteq Nat
    /\ ~(((-B)..0) \subseteq Nat)
    /\ ((-B)..B) \subseteq Int
    /\ {C+1} \subseteq C..C+2
    /\ ~({C+3} \subseteq C..C+2)
    /\ (C..C+2) \subseteq {C, C+1, C+2, 0}
    /\ \E y \in C..C+2 : y = x
    /\ {y - C : y \in C..C+2} = 0..2
    /\ (CHOOSE y \in C..C+2 : y > C) = C + 1
====
