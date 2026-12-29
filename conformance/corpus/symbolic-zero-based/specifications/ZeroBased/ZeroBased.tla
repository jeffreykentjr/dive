---- MODULE ZeroBased ----
\* A function on 0..n-1 is no sequence, so it equals no tuple. One on
\* 1..n equals the tuple of its values.
EXTENDS Integers, Sequences
VARIABLES f, g, s
Init == f = [i \in 0..1 |-> 0] /\ g = [i \in 1..2 |-> 0] /\ s = <<>>
Next == \/ \E i \in 0..1 : f' = [f EXCEPT ![i] = 1 - @] /\ UNCHANGED <<g, s>>
        \/ \E i \in 1..2 : g' = [g EXCEPT ![i] = 1 - @] /\ UNCHANGED <<f, s>>
        \/ Len(s) < 2 /\ \E v \in 0..1 : s' = Append(s, v) /\ UNCHANGED <<f, g>>
NoTuple == f # <<>> /\ <<>> # f /\ f # <<0, 0>> /\ <<0, 0>> # f /\ f # s /\ s # f
SomeTuple == /\ (g = <<0, 1>>) <=> (g[1] = 0 /\ g[2] = 1)
             /\ (g = s) <=> (Len(s) = 2 /\ g[1] = s[1] /\ g[2] = s[2])
Spec == Init /\ [][Next]_<<f, g, s>>
====
