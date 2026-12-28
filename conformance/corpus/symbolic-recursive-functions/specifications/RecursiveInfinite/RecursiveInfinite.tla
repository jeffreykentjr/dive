---- MODULE RecursiveInfinite ----
EXTENDS Integers, FiniteSets
(* Domains that no search can list. The closure of a relation is a function
   of two nodes, computed at each length up to the number of nodes. *)
VARIABLES vEdge, vStep
Node == 1..3
Closure(r) ==
  LET paths[n \in Nat] ==
        [a, b \in Node |-> IF n = 0 THEN r[a, b]
                           ELSE \/ paths[n - 1][a, b]
                                \/ \E c \in Node : paths[n - 1][a, c] /\ paths[n - 1][c, b]]
  IN  paths[Cardinality(Node)]
down[n \in Int] == IF n <= -2 THEN 0 ELSE down[n - 1] + 1
half[n \in Nat \ {0}] == IF n = 1 THEN 0 ELSE half[n \div 2] + 1
even[n \in {k \in Nat : k # 7}] == n = 0 \/ (n > 1 /\ even[n - 2])
sum[f \in [Node -> Nat]] == IF f[1] = 0 THEN f[2] + f[3] ELSE sum[[f EXCEPT ![1] = @ - 1]] + 1
TypeOK == vEdge \in [Node \X Node -> BOOLEAN] /\ vStep \in 0..3
Init == vEdge = [e \in Node \X Node |-> FALSE] /\ vStep = 0
Next == \E a, b \in Node :
          /\ a # b
          /\ ~Closure(vEdge)[b, a]
          /\ vStep < 2 \/ even[vStep]
          /\ vStep' = half[down[vStep] + 1] + 1
          /\ vEdge' = [vEdge EXCEPT ![a, b] = TRUE]
Inv == /\ LET all == Closure(vEdge) IN \A n \in Node : ~all[n, n]
       /\ down[vStep] = vStep + 2
       /\ even[vStep] <=> vStep % 2 = 0
       /\ sum[[n \in Node |-> vStep]] = 3 * vStep
====
