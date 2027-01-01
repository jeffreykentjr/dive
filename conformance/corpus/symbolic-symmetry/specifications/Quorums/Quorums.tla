---- MODULE Quorums ----
(* Decide has a step for each round, each quorum that voted in it and each
   vote of that quorum. Many of them are enabled together and take the same
   value. SYMMETRY must keep how many steps each state has: one decision
   diagram for that number is far larger than those of the steps. *)
EXTENDS Integers, FiniteSets, TLC

CONSTANTS Voters, Values, Rounds, Limit, Twice, none

VARIABLES votes, decided

Vote == [by : Voters, value : Values, at : Rounds]

Quorums == {q \in SUBSET Voters : Cardinality(q) = Cardinality(Voters) - 1}

TypeOK == votes \subseteq Vote /\ decided \in Values \cup {none}

Init == votes = {} /\ decided = none

Cast ==
    /\ Cardinality(votes) < Limit
    /\ \E p \in Voters, v \in Values, r \in Rounds :
        /\ \A m \in votes : ~(m.by = p /\ m.at = r)
        /\ votes' = votes \cup {[by |-> p, value |-> v, at |-> r]}
    /\ UNCHANGED decided

Decide ==
    /\ UNCHANGED votes
    /\ \E r \in Rounds, q \in Quorums :
        LET M == {m \in votes : m.at = r /\ m.by \in q}
        IN  /\ \A p \in q : \E m \in M : m.by = p
            /\ \E m \in M : decided' = m.value

Next == Cast \/ Decide \/ (Twice /\ Decide)

Backed == decided # none => \E m \in votes : m.value = decided
Undecided == decided = none

Sym == Permutations(Voters) \cup Permutations(Values)
====
