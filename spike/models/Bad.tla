---- MODULE Bad ----
EXTENDS Integers, FiniteSets
CONSTANT S
VARIABLES got, msgs, x
vars == <<got, msgs, x>>
TypeOK == got \in [{1,2} -> SUBSET S] /\ msgs \subseteq S /\ x \in 0..5
Init == got = [p \in {1,2} |-> {}] /\ msgs = {} /\ x = 0
Send == \E m \in S : msgs' = msgs \cup {m} /\ UNCHANGED <<got, x>>
Recv(p) == \E r \in SUBSET S : /\ r \subseteq msgs
  /\ got' = [got EXCEPT ![p] = r]
  /\ x' = Cardinality(r)
  /\ UNCHANGED msgs
Next == Send \/ \E p \in {1,2} : Recv(p)
Inv == x < 4 \/ got[1] = {}
====
