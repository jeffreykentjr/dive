---- MODULE ChannelsFull ----
\* Two channels. Each action takes the channel it changes as an argument.
EXTENDS Integers, Sequences
VARIABLES left, right, last
Send(q, m) == Len(q) < 2 /\ q' = Append(q, m)
Lose(q) == /\ q # <<>>
           /\ \E i \in 1..Len(q) :
                q' = [j \in 1..(Len(q) - 1) |-> IF j < i THEN q[j] ELSE q[j + 1]]
Notify(q) == \/ q = <<>> /\ UNCHANGED q
             \/ q # <<>> /\ q' = Tail(q)
Both(v, w) == UNCHANGED <<v, w>>
Same(v) == UNCHANGED v
Other(q, r) == Lose(q) /\ Same(r)
Init == left = <<>> /\ right = <<>> /\ last = 0
Next == \/ \E m \in 1..2 : Send(left, m) /\ last' = m /\ Notify(right)
        \/ \E m \in 1..2 : Send(right, m) /\ Both(left, last)
        \/ Other(left, right) /\ Same(last)
        \/ Other(right, left) /\ last' = Len(right')
        \/ last # 0 /\ last' = 0 /\ Same(<<left, right>>)
Spec == Init /\ [][Next]_<<left, right, last>>
\* Violated.
NeverFull == ~(Len(left) = 2 /\ Len(right) = 2)
====
