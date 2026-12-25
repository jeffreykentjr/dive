---- MODULE Queue ----
EXTENDS Naturals, Sequences
VARIABLES q, got
Init == q = <<>> /\ got = 0
Put == Len(q) < 3 /\ \E v \in 1..2 : q' = Append(q, v) /\ got' = got
Get == q # <<>> /\ got' = Head(q) /\ q' = Tail(q)
Next == Put \/ Get
Bounded == Len(q) <= 3
====
