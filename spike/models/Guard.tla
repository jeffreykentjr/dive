---- MODULE Guard ----
EXTENDS Integers, FiniteSets
CONSTANT S
VARIABLES got, msgs, x
vars == <<got, msgs, x>>
TypeOK == got \in [{1,2} -> SUBSET S] /\ msgs \subseteq S /\ x \in 0..5
Init == got = [p \in {1,2} |-> {}] /\ msgs = {} /\ x = 0
Send == \E m \in S : msgs' = msgs \cup {m} /\ UNCHANGED <<got, x>>
A(p) == /\ \A a \in S : \A b \in S : \E c \in S : (c \in msgs \/ a = c \/ b = c)
  /\ x' = (IF x < 2 THEN x + 1 ELSE x)
  /\ UNCHANGED <<got, msgs>>
Next == Send \/ \E p \in {1,2} : A(p)
====
