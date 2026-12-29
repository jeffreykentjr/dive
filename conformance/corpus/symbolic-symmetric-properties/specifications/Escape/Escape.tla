---- MODULE Escape ----
\* Interchangeable processes hold interchangeable values or None. Collect puts
\* a value in `last`, which TypeOK bounds without None: in the reachable states
\* a full process holds a value.
EXTENDS TLC, Naturals
CONSTANTS P, V, None
VARIABLES held, full, last
Init == /\ held = [p \in P |-> None]
        /\ full = {}
        /\ last \in V
Fill(p, v) == /\ p \notin full
              /\ held' = [held EXCEPT ![p] = v]
              /\ full' = full \cup {p}
              /\ UNCHANGED last
Collect(p) == /\ p \in full
              /\ last' = held[p]
              /\ held' = [held EXCEPT ![p] = None]
              /\ full' = full \ {p}
Next == \E p \in P : Collect(p) \/ \E v \in V : Fill(p, v)
Spec == Init /\ [][Next]_<<held, full, last>>
TypeOK == /\ held \in [P -> V \cup {None}]
          /\ full \in SUBSET P
          /\ last \in V
\* Violated once two processes hold one value.
Different == \A p, q \in full : held[p] = held[q] => p = q
Sym == Permutations(P) \cup Permutations(V)
====
