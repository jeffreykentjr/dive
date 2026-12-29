---- MODULE SortedViolated ----
\* Transactions end in any order. An invariant sorts the committed ones, which
\* are records, by their identifier.
EXTENDS Integers, FiniteSets, Sequences, SequencesExt
VARIABLE history
Event == [id : 1..3, status : {"committed", "invalid"}]
Init == history = <<>>
Next == \E e \in Event : /\ Len(history) < 3
                         /\ \A i \in DOMAIN history : history[i].id # e.id
                         /\ history' = Append(history, e)
Committed == {i \in DOMAIN history : history[i].status = "committed"}
Ordered == SetToSortSeq({history[i] : i \in Committed}, LAMBDA x, y : x.id < y.id)
\* Violated by a commit in another order.
InHistory == Len(history) = 3 /\ Len(Ordered) = 3 => Ordered = history
====
