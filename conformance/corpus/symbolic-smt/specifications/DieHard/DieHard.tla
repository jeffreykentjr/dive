---- MODULE DieHard ----
EXTENDS Naturals
VARIABLES big, small
Init == big = 0 /\ small = 0
Min(a, b) == IF a < b THEN a ELSE b
FillSmall == small' = 3 /\ UNCHANGED big
FillBig == big' = 5 /\ UNCHANGED small
EmptySmall == small' = 0 /\ UNCHANGED big
EmptyBig == big' = 0 /\ UNCHANGED small
SmallToBig == LET p == Min(big + small, 5) - big IN big' = big + p /\ small' = small - p
BigToSmall == LET p == Min(big + small, 3) - small IN small' = small + p /\ big' = big - p
Next == FillSmall \/ FillBig \/ EmptySmall \/ EmptyBig \/ SmallToBig \/ BigToSmall
NotFour == big # 4
====
