---- MODULE LargeSetUse ----
\* Questions about a set too large to build (issue #2272). TLC answers these
\* from the set's expression.
EXTENDS Naturals, FiniteSets
VARIABLE x

Big == {f \in [1..9 -> 1..9] : f[1] < 9}
One == [i \in 1..9 |-> 1]
Nine == [i \in 1..9 |-> 9]
Subsets == SUBSET (1..30)

Init == x = 0
Step == x < 2 /\ x' = x + 1

Reads ==
  /\ One \in Big
  /\ Nine \notin Big
  /\ {} \subseteq Big
  /\ {One} \subseteq Big
  /\ ~({One, Nine} \subseteq Big)
  /\ {One} \in SUBSET Big
  /\ (Big \cap {One, Nine}) = {One}
  /\ IsFiniteSet(Big)
  /\ Subsets \subseteq Subsets
  /\ Step
====
