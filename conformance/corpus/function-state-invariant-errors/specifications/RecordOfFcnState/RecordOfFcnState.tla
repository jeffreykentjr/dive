---- MODULE RecordOfFcnState ----
\* An invariant indexes a sequence field of a record whose other field is a
\* function with a string domain (#1769).
EXTENDS Naturals, Sequences
VARIABLES r
Init == r = [n |-> 0, a |-> <<0, 0>>, f |-> [i \in {"p", "q"} |-> 0]]
Next == r' = [r EXCEPT !.n = (@ + 1) % 4, !.f["p"] = 1 - @]
Small == r.a[r.n + 1] = 0
====
