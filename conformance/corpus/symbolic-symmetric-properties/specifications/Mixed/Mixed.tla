---- MODULE Mixed ----
\* Interchangeable acceptors vote for interchangeable values. The invariant
\* gives the bounds of the variables beside other conjuncts.
EXTENDS TLC, Integers
CONSTANTS P, V
VARIABLES votes, last
Init == votes = [p \in P |-> {}] /\ last = [p \in P |-> -1]
Vote(p, b, v) == /\ last[p] < b
                 /\ \A q \in P, w \in V : <<b, w>> \in votes[q] => w = v
                 /\ votes' = [votes EXCEPT ![p] = @ \cup {<<b, v>>}]
                 /\ last' = [last EXCEPT ![p] = b]
Next == \E p \in P, b \in 0..1, v \in V : Vote(p, b, v)
Spec == Init /\ [][Next]_<<votes, last>>
TypeOK == /\ votes \in [P -> SUBSET ((0..1) \X V)]
          /\ last \in [P -> (0..1) \cup {-1}]
OneValue == \A p, q \in P, b \in 0..1, v, w \in V :
               <<b, v>> \in votes[p] /\ <<b, w>> \in votes[q] => v = w
Inv == OneValue /\ TypeOK
\* Violated once two acceptors vote.
Bad == TypeOK /\ \A p, q \in P : last[p] >= 0 /\ last[q] >= 0 => p = q
Sym == Permutations(P) \cup Permutations(V)
====
