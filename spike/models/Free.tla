---- MODULE Free ----
EXTENDS Integers, FiniteSets
CONSTANT S
VARIABLES got, msgs, x
vars == <<got, msgs, x>>
TypeOK == got \in [{1,2} -> SUBSET S] /\ msgs \subseteq S /\ x \in 0..5
Init == got = [p \in {1,2} |-> {}] /\ msgs = {} /\ x = 0
Send == \E m \in S : msgs' = msgs \cup {m} /\ UNCHANGED <<got, x>>
Pick == \E r \in SUBSET S : x' = (IF x < 2 THEN x + 1 ELSE x) /\ UNCHANGED <<got, msgs>>
Next == Send \/ Pick
====
