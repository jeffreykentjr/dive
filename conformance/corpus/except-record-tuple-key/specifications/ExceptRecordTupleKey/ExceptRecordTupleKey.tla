---- MODULE ExceptRecordTupleKey ----
\* `<<1, 2>>` and `<<>>` are no field names, which TLA+ determines: a string is
\* the tuple of its characters, of another length. EXCEPT leaves the record
\* unchanged. TLC stops: a record takes string arguments only (D-068).
EXTENDS Naturals
VARIABLES x, r
TypeOK == x \in 0..1 /\ r \in [a : 0..1]
Init == x = 0 /\ r = [a |-> 0]
Next == x' = 1 - x /\ UNCHANGED r
Inv == /\ x \in 0..1
       /\ [r EXCEPT ![<<1, 2>>] = 5] = r
       /\ [[a |-> x] EXCEPT ![<<>>] = 2] = [a |-> x]
       /\ [(CHOOSE s \in [a : {x}] : TRUE) EXCEPT ![<<1, 2>>] = 2] = [a |-> x]
====
