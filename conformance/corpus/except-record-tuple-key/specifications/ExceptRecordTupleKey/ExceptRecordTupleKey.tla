---- MODULE ExceptRecordTupleKey ----
\* `<<1, 2>>` and `<<>>` are no field names, which TLA+ determines: a string is
\* the tuple of its characters, of another length. EXCEPT leaves the record
\* unchanged. TLC stops: a record takes string arguments only (D-068).
EXTENDS Naturals
VARIABLE x
TypeOK == x \in 0..1
Init == x = 0
Next == x' = 1 - x
Inv == /\ [[a |-> 0] EXCEPT ![<<1, 2>>] = 5] = [a |-> 0]
       /\ [[a |-> x] EXCEPT ![<<>>] = 2] = [a |-> x]
       /\ [(CHOOSE s \in [a : {x}] : TRUE) EXCEPT ![<<1, 2>>] = 2] = [a |-> x]
====
