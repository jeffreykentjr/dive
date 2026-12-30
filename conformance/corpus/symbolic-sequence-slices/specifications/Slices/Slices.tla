---- MODULE Slices ----
(* The queue has 126 values. Each step reads slices of it, with bounds that
   depend on the state or not. *)
EXTENDS Integers, Sequences

VARIABLES queue, taken, seen

Sorted(s) == \A i \in 1..(Len(s) - 1) : s[i] <= s[i + 1]

Drop(s, i) == SubSeq(s, 1, i - 1) \o SubSeq(s, i + 1, Len(s))

Init ==
    /\ queue \in {s \in [1..5 -> 0..3] : Sorted(s)}
    /\ taken = 0
    /\ seen = 0

Take ==
    \E i \in 1..Len(queue) :
        /\ queue' = Drop(queue, i)
        /\ taken' = taken + 1
        /\ seen' = queue[i]

Look ==
    /\ Len(queue) >= 3
    /\ seen' = SubSeq(queue, 1, 3)[2]
    /\ UNCHANGED <<queue, taken>>

(* The same slice where the queue can be shorter. *)
LookOutside ==
    /\ seen' = Len(SubSeq(queue, 1, 3))
    /\ UNCHANGED <<queue, taken>>

Next == Take \/ Look
NextOutside == Take \/ Look \/ LookOutside

InOrder == Sorted(queue) /\ Len(queue) + taken = 5
NeverLast == ~(taken = 4 /\ queue = <<3>> /\ seen = 0)
====
