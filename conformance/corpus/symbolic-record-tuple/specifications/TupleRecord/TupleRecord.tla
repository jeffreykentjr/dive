---- MODULE TupleRecord ----
\* A pair is a function on 1..2 and a record of three fields one on three
\* names, so they differ. The records of two fields never reach the test.
EXTENDS Naturals, Sequences
VARIABLE log
Init == log = <<>>
Sent == [type |-> "sent", id |-> <<1, Len(log) + 1>>]
Done == [type |-> "done", id |-> <<1, Len(log)>>, status |-> "ok"]
Next == Len(log) < 3 /\ (log' = Append(log, Sent) \/ log' = Append(log, Done))
Spec == Init /\ [][Next]_log
Dones == {i \in DOMAIN log : log[i].type = "done"}
Differ == \A i \in DOMAIN log : \A j \in Dones : log[i].id # log[j]
====
