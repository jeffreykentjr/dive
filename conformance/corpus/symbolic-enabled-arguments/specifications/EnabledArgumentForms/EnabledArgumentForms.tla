---- MODULE EnabledArgumentForms ----
EXTENDS Integers
(* Each form puts x' inside an ENABLED that assigns x itself, in a step that
   assigns 5 to x. Inner holds for the query's own x', Outer for the step's. *)
VARIABLES x, y
Inner(p) == ENABLED (x' = 1 /\ p = 1)
Outer(p) == ENABLED (x' = 1 /\ p = 5)
Forward(p) == Inner(p)
Nested(p) == ENABLED (x' = 1 /\ ENABLED (x' = 2 /\ p = 2))
Assigns(p) == ENABLED (p = 1 /\ x' = 1)
Holds(p) == ENABLED (x' = 1 /\ p)
InLet(p) == LET v == p IN ENABLED (x' = 1 /\ v = 1)
Apply(F(_)) == F(1)
Twice(F(_), p) == F(p)
Query[i \in 0..5] == ENABLED (x' = 1 /\ i = 5)
Either(p) == ENABLED (x' = 2 /\ (p \/ x = 7))
Forms ==
    /\ Inner(x') /\ ~Outer(x') /\ Inner(x' + 0) /\ Inner((x + 0)')
    /\ Forward(x') /\ Nested(x') /\ Assigns(x') /\ InLet(x')
    /\ Holds(x' = 1) /\ ~Holds(x' = 5) /\ ~Holds(UNCHANGED x)
    /\ Holds(x' = 1 \/ x' = 2) /\ Holds(\A i \in {5, 6} : x' # i)
    /\ Either(x' = 1 \/ x' = 2) /\ ~Either(x' = 5)
    /\ LET v == x' w == v IN ENABLED (x' = 1 /\ w = 1)
    /\ LET v == x' F(u) == ENABLED (x' = u /\ v = 1) IN F(1)
    /\ Apply(LAMBDA u : ENABLED (x' = u /\ x' = 1))
    /\ Twice(LAMBDA u : ENABLED (x' = 1 /\ u = 1), x')
    \* A bound variable holds the value it was bound to.
    /\ \E i \in {x'} : Outer(i)
    /\ Query[x']
Init == x = 0 /\ y = 0
Next == x' = 5 /\ y' = IF Forms THEN 1 ELSE 2
Inv == y # 2
====
