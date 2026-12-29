---- MODULE DirectedPathViolation ----
EXTENDS Integers, FiniteSets, Graphs
(* Paths in a graph whose nodes and edges depend on the state. *)
CONSTANTS a, b, c
VARIABLES nodes, edges, here
Procs == {a, b, c}
G == [node |-> nodes, edge |-> edges]
TypeOK == nodes \in SUBSET Procs /\ edges \in SUBSET (Procs \X Procs) /\ here \in Procs
Init == nodes = {a} /\ edges = {} /\ here = a
Next == \/ \E p \in Procs : p \notin nodes /\ nodes' = nodes \cup {p} /\ UNCHANGED <<edges, here>>
        \/ \E p \in Procs \ {here} : /\ edges' = edges \cup {<<here, p>>}
                                     /\ here' = p
                                     /\ nodes' = nodes
Reach == {p \in Procs : AreConnectedIn(a, p, G)}
Closed == \A e \in edges : e[1] \in Reach /\ e[2] \in nodes => e[2] \in Reach
Inv == /\ a \in Reach /\ Reach \subseteq nodes /\ Closed
       /\ AreConnectedIn(here, here, G) <=> here \in nodes
       /\ nodes = Procs /\ here # a => ~AreConnectedIn(here, a, G)
====
