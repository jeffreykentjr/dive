---- MODULE Recursion ----
(* RECURSIVE operators over a set and a number that depend on the state. *)
EXTENDS Naturals
VARIABLES chosen, n

RECURSIVE Sum(_)
Sum(S) == IF S = {} THEN 0
          ELSE LET e == CHOOSE e \in S : TRUE IN e + Sum(S \ {e})

RECURSIVE Count(_)
Count(S) == CASE S = {} -> 0
              [] OTHER -> LET e == CHOOSE e \in S : TRUE IN 1 + Count(S \ {e})

RECURSIVE Triangle(_)
Triangle(k) == IF k = 0 THEN 0 ELSE k + Triangle(k - 1)

Init == chosen = {} /\ n = 0

Add(e) == /\ e \notin chosen
          /\ Sum(chosen) + e <= 5
          /\ chosen' = chosen \cup {e}
          /\ n' = Count(chosen)

Drop == /\ chosen # {}
        /\ chosen' = {}
        /\ n' = n

Next == (\E e \in 1..3 : Add(e)) \/ Drop

TypeInvariant == chosen \in SUBSET (1..3) /\ n \in 0..2

Holds == Sum(chosen) <= 5 /\ Triangle(n) <= 6

Fails == Triangle(Count(chosen)) < 3
====
