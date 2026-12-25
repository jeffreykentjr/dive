---- MODULE Ring ----
EXTENDS Naturals
CONSTANT N
VARIABLES token, seen
Node == 0 .. N-1
Init == token = 0 /\ seen = [i \in Node |-> FALSE]
Pass == /\ ~ seen[token]
        /\ seen' = [seen EXCEPT ![token] = TRUE]
        /\ \E d \in {1, 2} : token' = (token + d) % N
Next == Pass
====
