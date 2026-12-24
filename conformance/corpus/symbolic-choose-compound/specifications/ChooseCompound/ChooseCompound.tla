---- MODULE ChooseCompound ----
\* CHOOSE over records, tuples and sets, alone and among several.
EXTENDS Naturals, FiniteSets
VARIABLE x
TypeOK == x \in 0..1
Init == x = 0
Next == x' = 1 - x
Inv == /\ (CHOOSE r \in [a : {x}] : TRUE) = [a |-> x]
       /\ (CHOOSE t \in {<<x, x>>} : TRUE) = <<x, x>>
       /\ (CHOOSE t \in {<<1, x>>, <<0, 1>>} : TRUE) = <<0, 1>>
       /\ (CHOOSE t \in {<<x, 1>>, <<x, 0>>} : TRUE) = <<x, 0>>
       /\ (CHOOSE t \in {<<0, 9>>, <<1>>} : TRUE) = <<1>>
       /\ (CHOOSE r \in [a : 0..1] : r.a >= x) = [a |-> x]
       /\ (CHOOSE s \in SUBSET (0..2) : Cardinality(s) = 2) = {0, 1}
       /\ (CHOOSE s \in {{0, 2}, {1}} : TRUE) = {1}
       /\ (CHOOSE s \in SUBSET (0..2) : x \in s) = {x}
====
