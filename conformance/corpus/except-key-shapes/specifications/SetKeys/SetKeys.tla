---- MODULE SetKeys ----
\* Keys outside the domain that TLC compares with every member (#2169).
EXTENDS Naturals
VARIABLE x
TypeOK == x \in 0..1
Init == x = 0
Next == x' = 1 - x
Inv == /\ [[k \in {{1}, {2}} |-> x] EXCEPT ![{3}] = 2] = [k \in {{1}, {2}} |-> x]
       /\ [[k \in {{1}, {2}} |-> x] EXCEPT ![{}] = 2] = [k \in {{1}, {2}} |-> x]
       /\ [[k \in {{1}, {2}} |-> x] EXCEPT ![{1, 2}] = 2] = [k \in {{1}, {2}} |-> x]
       /\ [[k \in {{1, 2}} |-> x] EXCEPT ![{1, 3}] = 2] = [k \in {{1, 2}} |-> x]
       /\ [[k \in {<<"a">>} |-> x] EXCEPT ![<<1, 2, 3>>] = 2] = [k \in {<<"a">>} |-> x]
       /\ [[k \in {<<"b", "c">>} |-> x] EXCEPT ![<<"a", 1>>] = 2] = [k \in {<<"b", "c">>} |-> x]
       /\ [[k \in {[a |-> 1]} |-> x] EXCEPT ![[b |-> "x"]] = 2] = [k \in {[a |-> 1]} |-> x]
====
