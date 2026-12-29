---- MODULE Components ----
EXTENDS Integers, FiniteSets, UndirectedGraphs
(* The components of an undirected graph as its edges are added. *)
CONSTANTS a, b, c, d
VARIABLES nodes, edges
Procs == {a, b, c, d}
G == [node |-> nodes, edge |-> edges]
Parts == ConnectedComponents(G)
TypeOK == nodes \in SUBSET Procs /\ edges \in SUBSET {{p, q} : p \in Procs, q \in Procs}
Init == nodes \in {Procs, {a, b, c}, {}} /\ edges = {}
Next == \E p, q \in Procs : /\ {p, q} \notin edges /\ Cardinality(edges) < 3
                            /\ edges' = edges \cup {{p, q}}
                            /\ nodes' = nodes
Inv == /\ UNION Parts = nodes
       /\ \A p, q \in nodes : AreConnectedIn(p, q, G) <=> \E s \in Parts : p \in s /\ q \in s
       /\ nodes = Procs => (IsStronglyConnected([node |-> Procs, edge |-> edges])
                              <=> Cardinality(Parts) = 1)
       /\ Cardinality(Parts) + Cardinality(edges) >= Cardinality(nodes)
====
