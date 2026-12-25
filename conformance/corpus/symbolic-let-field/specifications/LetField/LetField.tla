---- MODULE LetField ----
EXTENDS Integers
VARIABLE st
P == {1, 2}
TypeOK == st \in [P -> [a : BOOLEAN, b : BOOLEAN, n : 0..2]]
Init == st = [p \in P |-> [a |-> TRUE, b |-> TRUE, n |-> 0]]
Step(p) == LET s == st[p]
               t == [ready |-> s.a \/ s.b]
           IN /\ t.ready
              /\ st' = [st EXCEPT ![p] = [a |-> FALSE, b |-> s.a, n |-> s.n + 1]]
Next == \E p \in P : Step(p)
Holds == \A p \in P : st[p].a => st[p].n = 0
====
