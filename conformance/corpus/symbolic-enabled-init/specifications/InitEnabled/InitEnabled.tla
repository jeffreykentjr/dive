---- MODULE InitEnabled ----
EXTENDS Integers
(* ENABLED in Init reads the state the conjuncts to its left have assigned,
   and the primed variables its own action assigns. Each form of Forms holds
   exactly when x = 1. *)
VARIABLES x, y
Own == INSTANCE Sub
Q(p) == ENABLED (x' = 1 /\ y' = 0 /\ p = 1)
Holds(p) == ENABLED (x' = 1 /\ y' = 0 /\ p)
Forward(p) == Q(p)
Apply(F(_)) == F(1)
Grow == x' = x + 1 /\ y' = y /\ x < 2
TypeInvariant == x \in 0..2 /\ y \in 0..1
Choices == x \in 0..2 /\ y \in 0..1
Forms ==
    /\ ENABLED (x' = 1 /\ y' = 0 /\ x = 1)
    /\ ENABLED (x = 1 /\ x' = 2 /\ y' = y)
    /\ ~ENABLED (x' = 1 /\ y' = 0 /\ x # 1)
    /\ ENABLED (x' = x + 1 /\ UNCHANGED y /\ x' = 2)
    /\ Q(x) /\ ~Q(x + 1) /\ Holds(x = 1) /\ Forward(x)
    /\ LET v == x IN ENABLED (x' = 0 /\ y' = 0 /\ v = 1)
    /\ LET v == IF x = 0 THEN 5 ELSE 2 \div x IN ENABLED (x' = 0 /\ y' = 0 /\ v = 2)
    /\ ~\A i \in 0..2 : ~ENABLED (x' = i /\ y' = 0 /\ i = 2 /\ x = 1)
    /\ Apply(LAMBDA u : ENABLED (x' = 0 /\ y' = 0 /\ x = u))
    /\ ENABLED (x' = 0 /\ y' = 0 /\ ENABLED (x' = 2 /\ y' = 0 /\ x = 1))
    /\ ENABLED <<Grow>>_x /\ ~ENABLED <<Grow>>_y
    /\ Own!Can /\ Own!Take(x)
Every == Choices /\ Forms
Primed == Choices /\ Q(x') /\ (LET v == x' IN ENABLED (x' = 2 /\ y' = 0 /\ v = 2)) /\ ~Q(x' + 1) /\ x = 1
Negated == Choices /\ ~Q(x)
Early == x \in 0..2 /\ ENABLED (x' = 1 /\ y' = 0 /\ x = 1) /\ y \in 0..1
Unassigned == x \in 0..2 /\ ENABLED (x' = 1 /\ y' = 0 /\ y = 0) /\ y \in 0..1
Value == x \in 0..2 /\ y = IF Q(x) THEN 1 ELSE 0
Next == UNCHANGED <<x, y>>
One == x = 1
Marked == (y = 1) <=> (x = 1)
====
