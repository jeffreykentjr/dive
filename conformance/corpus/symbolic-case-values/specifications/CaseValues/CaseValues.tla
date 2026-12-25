---- MODULE CaseValues ----
(* CASE values and labels. The guards of Count overlap at n = 2, where TLC
   takes the first arm, and neither holds at n = 3, which is not reached. *)
EXTENDS Naturals
VARIABLES pc, n
P == {0, 1, 2}

Init ==
  /\ pc = [p \in P |-> CASE p = 1 -> "b" [] p = 2 -> "c" [] OTHER -> "a"]
  /\ n = 0

Count == CASE n = 2 -> 0 [] n <= 2 -> n + 1

Step(p) ==
  /\ pc' = [pc EXCEPT ![p] = CASE pc[p] = "a" -> "b"
                              [] pc[p] = "b" -> "c"
                              [] pc[p] = "c" -> "a"]
  /\ G:: pc[p] \in {"a", "b", "c"}
  /\ n' = V:: Count

Next == \E p \in P : A(p):: Step(p)

TypeInvariant ==
  /\ T1:: pc \in [P -> {"a", "b", "c"}]
  /\ T2:: n \in 0..3

Holds == CASE n = 0 -> pc[1] # pc[0] \/ pc[1] = pc[0] [] OTHER -> L:: n < 3

Fails == CASE n = 2 -> pc[0] = "a" [] OTHER -> TRUE
====
