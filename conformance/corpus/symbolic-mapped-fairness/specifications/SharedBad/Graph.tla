---- MODULE Graph ----
EXTENDS Integers
CONSTANTS Nodes, Succ
Last == CHOOSE n \in Nodes : Succ[n] = n
====
