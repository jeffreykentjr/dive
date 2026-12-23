---- MODULE Dead ----
EXTENDS Integers, FiniteSets
CONSTANT S
VARIABLES got, msgs, x
vars == <<got, msgs, x>>
TypeOK == got \in [{1,2} -> SUBSET S] /\ msgs \subseteq S /\ x \in 0..5
Init == got = [p \in {1,2} |-> {}] /\ msgs = {} /\ x = 0
Next == /\ x < 2
  /\ \E r \in SUBSET S : /\ Cardinality(r) = x + 1
       /\ got' = [got EXCEPT ![1] = r]
  /\ x' = x + 1 /\ UNCHANGED msgs
====
