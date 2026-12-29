---- MODULE TupleRecordUnreached ----
\* The comparison TLA+ leaves open is never reached.
EXTENDS Naturals, Sequences
VARIABLE log
Init == log = <<>>
Sent == [type |-> "sent", id |-> <<1, Len(log) + 1>>]
Done == [type |-> "done", id |-> <<1, Len(log)>>, status |-> "ok"]
Next == Len(log) < 3 /\ (log' = Append(log, Sent) \/ log' = Append(log, Done))
Spec == Init /\ [][Next]_log
Dones == {i \in DOMAIN log : log[i].type = "done"}
Differ == \A i, j \in DOMAIN log : Len(log) = 4 => log[i].id # log[j]
====
