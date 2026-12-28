---- MODULE RecursiveShapes ----
EXTENDS Integers, FiniteSets
(* Functions of several variables and of a tuple, one defined inside the
   body of another, and one over a set that depends on the state. *)
VARIABLES vStep, vSeen
diagonal[i, j \in 0..3] == IF i = 0 \/ j = 0 THEN i + j ELSE diagonal[i - 1, j - 1]
left[i \in 0..3, t \in SUBSET (1..3)] ==
  IF i = 0 THEN Cardinality(t) ELSE left[i - 1, t \ {i}]
pair[<<i, j>> \in (0..3) \X (0..3)] == IF i = 0 THEN j ELSE pair[<<i - 1, j>>]
outer[n \in 0..3] ==
  IF n = 0 THEN 0
  ELSE LET inner[k \in 0..3] == IF k = 0 THEN outer[n - 1] ELSE inner[k - 1] + 1
       IN  inner[n]
Largest == LET top[T \in SUBSET vSeen] ==
                 IF T = {} THEN 0
                 ELSE LET rest == [e \in T |-> top[T \ {e}]]
                      IN  IF \E e \in T : e > rest[e]
                          THEN CHOOSE e \in T : e > rest[e]
                          ELSE 0
           IN  top[vSeen]
TypeOK == vStep \in 0..3 /\ vSeen \in SUBSET (1..3)
Init == vStep = 0 /\ vSeen = {}
Next == /\ vStep < 3
        /\ vStep' = vStep + 1
        /\ \E e \in 1..3 : vSeen' = vSeen \cup {e}
Inv == /\ diagonal[vStep, 1] = IF vStep = 0 THEN 1 ELSE vStep - 1
       /\ left[vStep, vSeen] = Cardinality(vSeen \ (1..vStep))
       /\ pair[<<vStep, vStep>>] = vStep
       /\ outer[vStep] = (vStep * (vStep + 1)) \div 2
       /\ \A e \in vSeen : e <= Largest
====
