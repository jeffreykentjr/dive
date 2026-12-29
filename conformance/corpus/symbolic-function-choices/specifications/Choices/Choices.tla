---- MODULE Choices ----
\* Binders over [1..n -> S], where n and S depend on the state.
EXTENDS Integers, Sequences, FiniteSets
VARIABLES items, row
vars == <<items, row>>
\* The members of a finite set as a sequence without repetition.
Listing(S) == CHOOSE f \in [1..Cardinality(S) -> S] :
                \A i, j \in DOMAIN f : f[i] = f[j] => i = j
Automorphisms(S) == {f \in [S -> S] : \A y \in S : \E x \in S : f[x] = y}
TypeOK == items \in SUBSET (1..3) /\ row \in UNION {[1..n -> 1..3] : n \in 0..3}
Init == items = {} /\ row = <<>>
Add == \E x \in (1..3) \ items : items' = items \cup {x} /\ row' = row
Fill == /\ items # {}
        /\ Len(row) < Cardinality(items)
        /\ \E f \in [1..Cardinality(items) -> items] : row' = f
        /\ items' = items
Next == Add \/ Fill
Spec == Init /\ [][Next]_vars
\* A union of record sets, one with a field that is a function.
Messages == [type : {"all"}, row : [1..2 -> 1..3]] \cup [type : {"count"}, size : 0..3]
Sent == /\ [type |-> "count", size |-> Len(row)] \in Messages
        /\ [type |-> "all", row |-> row] \in Messages <=> Len(row) = 2
Listed == /\ Len(Listing(items)) = Cardinality(items)
          /\ \A i, j \in 1..Cardinality(items) : i < j => Listing(items)[i] < Listing(items)[j]
Factorial == [n \in 0..3 |-> IF n < 2 THEN 1 ELSE IF n = 2 THEN 2 ELSE 6]
Counted == Cardinality(Automorphisms(DOMAIN row)) = Factorial[Len(row)]
====
