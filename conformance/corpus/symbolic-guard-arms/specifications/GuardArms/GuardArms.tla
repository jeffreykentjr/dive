---- MODULE GuardArms ----
(* State-level disjunctions before an assignment, with arms that are a
   definition, an operator, `\A` and `\E`. TLC walks each arm, so arms that
   overlap, and each witness of `\E`, count a successor each. *)
EXTENDS Naturals
VARIABLES x, seen
P == {0, 1, 2}

AllSeen == \A p \in P : seen[p]
Fresh(p) == \/ ~seen[p]
            \/ p = x

Init == x = 0 /\ seen = [p \in P |-> FALSE]

Visit(p) ==
  /\ Fresh(p) \/ AllSeen \/ (p = 0 /\ (TRUE \/ TRUE))
  /\ x' = p
  /\ seen' = [seen EXCEPT ![p] = TRUE]

Reset ==
  /\ AllSeen \/ \E p \in P : seen[p] /\ p = x
  /\ x' = 0
  /\ seen' = seen

Next == (\E p \in P : Visit(p)) \/ Reset

TypeInvariant == x \in P /\ seen \in [P -> BOOLEAN]

Fails == ~AllSeen
====
