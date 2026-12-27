---- MODULE ChooseDead ----
\* A choice with no witness that an earlier disjunct keeps from being read.
EXTENDS Integers
CONSTANTS Top, Shift
VARIABLE x
Above(z) == CHOOSE y \in 1..3 : y > z
ASSUME \E z \in 0..Top : Above(z) = z + Shift
TypeInvariant == x \in 0..3
Init == x = 0
Next == x' = (x + 1) % 4
\* At x = 3 the choice for z = 3 has no witness, and z = 0 already holds.
Found == \E z \in 0..x : Above(z) = z + 1
\* False at x = 2, before any choice lacks a witness.
Missed == x < 2 \/ \E z \in 0..x : Above(z) = z + 2
\* At x = 3 only z = 3 is left, so TLC reads the choice and stops.
Read == \E z \in 0..x : (x < 3 \/ z = 3) /\ Above(z) = z + 1
====
