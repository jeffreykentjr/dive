---- MODULE RecursiveBroken ----
EXTENDS Integers, FiniteSets, Sequences
(* RecursiveValues with a sum that leaves out what the last step added. *)
CONSTANT Proc
VARIABLES vCount, vSeen, vTotal
Sum(S) == LET sum[T \in SUBSET S] ==
                IF T = {} THEN 0
                ELSE LET p == CHOOSE q \in T : TRUE
                     IN  vCount[p] + sum[T \ {p}]
          IN  sum[S]
fact[n \in 0..4] == IF n = 0 THEN 1 ELSE n * fact[n - 1]
even[n \in 0..6] == n = 0 \/ (n > 1 /\ even[n - 2])
TypeOK == /\ vCount \in [Proc -> 0..2]
          /\ vSeen \in SUBSET Proc
          /\ vTotal \in 0..6
Init == /\ vCount = [p \in Proc |-> fact[1] - 1]
        /\ vSeen = {}
        /\ vTotal = Sum(Proc)
Next == \E p \in Proc :
          /\ vCount[p] < fact[2]
          /\ vCount' = [vCount EXCEPT ![p] = @ + 1]
          /\ vSeen' = IF even[vTotal] THEN vSeen \cup {p} ELSE vSeen \ {p}
          /\ vTotal' = IF vTotal = 2 THEN 2 ELSE Sum(Proc) + 1
Inv == /\ vTotal = Sum(Proc)
       /\ Sum(vSeen) <= vTotal
       /\ fact[vCount[CHOOSE p \in Proc : TRUE]] <= 2
====
