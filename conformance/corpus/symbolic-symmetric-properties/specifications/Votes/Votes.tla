---- MODULE Votes ----
\* Votes of interchangeable processes for interchangeable values.
EXTENDS TLC, FiniteSets
CONSTANTS P, V
VARIABLE sent
Votes == [from : P, for : V]
Init == sent = {}
Next == \E m \in Votes : (\A n \in sent : n.from # m.from) /\ sent' = sent \cup {m}
Spec == Init /\ [][Next]_sent
TypeOK == sent \subseteq Votes
Sym == Permutations(P) \cup Permutations(V)
\* Holds.
Grows == sent = {} /\ [][sent \subseteq sent']_sent
\* Violated by the second vote for one value.
Differ == [][\A m, n \in sent' : m.for = n.for => m.from = n.from]_sent
====
