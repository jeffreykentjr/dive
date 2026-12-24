---- MODULE Inner ----
EXTENDS Naturals
CONSTANTS Limit, Plus(_, _), Step(_)
VARIABLES count, sum, pair, table
Advance == count < Limit /\ count' = Step(count)
Total == Plus(pair[1], pair[2])
Small == sum <= Limit + 2
Grows == sum' >= sum
Ahead == table[2] = Plus(count, 2)
====
