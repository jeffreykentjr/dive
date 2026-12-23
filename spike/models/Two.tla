---- MODULE Two ----
EXTENDS Integers, FiniteSets
CONSTANT S
VARIABLES got, msgs, x
vars == <<got, msgs, x>>
TypeOK == got \in [{1,2} -> SUBSET S] /\ msgs \subseteq S /\ x \in 0..5
Init == got = [p \in {1,2} |-> {}] /\ msgs = {} /\ x = 0
Send == \E m \in S : msgs' = msgs \cup {m} /\ UNCHANGED <<got, x>>
Both == \E r \in SUBSET S : \E q \in SUBSET S : /\ r \subseteq msgs /\ q \subseteq r
  /\ got' = [p \in {1,2} |-> IF p = 1 THEN r ELSE q]
  /\ UNCHANGED <<msgs, x>>
Next == Send \/ Both
====
