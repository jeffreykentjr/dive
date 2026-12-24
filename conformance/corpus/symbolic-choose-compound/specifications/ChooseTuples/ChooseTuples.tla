---- MODULE ChooseTuples ----
\* A choice among tuples in an action.
VARIABLE x
TypeInvariant == x \in {0, 1}
Init == x = 0
Next == x' = IF (CHOOSE t \in {<<1>>, <<2>>} : TRUE) = <<1>> THEN 0 ELSE 1
====
