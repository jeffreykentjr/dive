---- MODULE RecordBoundBad ----
EXTENDS Integers
VARIABLES pending, floor
R == [at : 0..1, up : {"y", "n"}]
TypeOK == pending \subseteq R /\ floor \in 0..1
Init == pending = R /\ floor = 0
F[e \in 0..1, r \in R] == r.at = e /\ floor = e
Serve(r) == r \in pending /\ floor = r.at /\ pending' = pending \ {r} /\ floor' = floor
Move == pending /= {} /\ floor' = 1 - floor /\ pending' = pending
Next == Move \/ \E r \in R : Serve(r)
vars == <<pending, floor>>
Spec == Init /\ [][Next]_vars /\ WF_vars(Move) /\ \A r \in R : SF_vars(Serve(r))
Served == \A r \in R : (r \in pending) ~> (\E e \in 0..1 : F[e, r] /\ <<e, r>> \in {<<r.at, r>>})
Stays == \A r \in R : []<>(\E e \in 0..1 : F[e, r])
====
