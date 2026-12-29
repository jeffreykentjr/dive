---- MODULE Partition ----
\* A sequence is sorted by swaps. A set of intervals partitions its positions.
EXTENDS Integers, Sequences, FiniteSets
VARIABLES row, parts
vars == <<row, parts>>
Positions == 1..Len(row)
Partitions == {P \in SUBSET SUBSET Positions :
                 /\ UNION P = Positions
                 /\ \A I \in P : \E low, high \in Positions : I = low..high
                 /\ \A I, J \in P : I # J => I \cap J = {}}
Init == row = <<>> /\ parts = {}
Grow == /\ Len(row) < 4
        /\ \E v \in 1..2 : row' = Append(row, v)
        /\ \E k \in 1..4 : k = Len(row) + 1 /\ parts' = parts \cup {{k}}
Join == \E I, J \in parts :
          /\ \E i \in I : i + 1 \in J /\ I # J
          /\ parts' = (parts \ {I, J}) \cup {I \cup J}
          /\ UNCHANGED row
Next == Grow \/ Join
Spec == Init /\ [][Next]_vars
Partitioned == row # <<>> => parts \in Partitions
====
