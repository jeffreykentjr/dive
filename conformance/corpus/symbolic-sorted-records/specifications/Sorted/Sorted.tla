---- MODULE Sorted ----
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
Increasing == \A i, j \in DOMAIN Ordered : i < j => Ordered[i].id < Ordered[j].id
\* SetToSeq lists the records in value order, here by identifier.
Listed == SetToSeq({history[i] : i \in Committed})
InOrder == \A i, j \in DOMAIN Listed : i < j => Listed[i].id < Listed[j].id
Complete == Len(Ordered) = Cardinality(Committed)
====
