---- MODULE Dyn ----
EXTENDS Integers, FiniteSets
CONSTANT S
VARIABLES got, msgs, x
vars == <<got, msgs, x>>
TypeOK == got \in [{1,2} -> SUBSET S] /\ msgs \subseteq S /\ x \in 0..5
Init == got = [p \in {1,2} |-> {}] /\ msgs = {} /\ x = 0
Send == \E m \in S : msgs' = msgs \cup {m} /\ UNCHANGED <<got, x>>
Take(p) == \E r \in SUBSET msgs : got' = [got EXCEPT ![p] = r] /\ UNCHANGED <<msgs, x>>
Next == Send \/ \E p \in {1,2} : Take(p)
====
