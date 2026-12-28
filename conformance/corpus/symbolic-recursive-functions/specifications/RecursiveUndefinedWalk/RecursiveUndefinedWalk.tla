---- MODULE RecursiveUndefinedWalk ----
EXTENDS Integers, Sequences
(* The quantifier's body is read again at the second member, where the first
   reading of the application met no value. That missing value must count
   again. *)
VARIABLE vStep
TypeOK == vStep \in 0..3
Init == vStep = 2
Next == vStep' = 3 - vStep
Inv == LET f[n \in 0..3] ==
             IF n = 1 THEN <<4, 6>>[n + 3]
             ELSE IF n <= 0 THEN 0
             ELSE LET unread == f[n - 1]
                      again == f[n - 1]
                  IN  again
       IN  ~(\A q \in {0, 2} : f[3 - vStep] # q + 5 /\ f[3 - vStep] \in 0..12)
====
