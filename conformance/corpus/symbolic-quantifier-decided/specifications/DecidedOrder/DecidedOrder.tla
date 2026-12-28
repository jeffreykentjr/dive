---- MODULE DecidedOrder ----
\* The order in which a walked \A takes the elements of its set (D-083).
EXTENDS Integers
VARIABLES x, y

TypeOK == x \in 0..1 /\ y \in 0..1
Init == x = 0 /\ y = 0
Flip == x' = 1 - x /\ y' = y

\* No value at 0, FALSE at 1 and TRUE at 2. TLC sorts the set and reads 0 first.
Half(m) == 2 \div m
Written == (\A m \in {1, 2, 0} : ~(Half(m) > 1)) /\ Flip
\* The body is one equation, FALSE at 1 again.
Sorted == (\A m \in {1, 2, 0} : Half(m) = 1) /\ Flip

\* FALSE at 1 and no value at 3. An invariant reads 0, then 1, and stops there.
Evaluated == ~(\A m \in {0, 1, 3} : 6 \div (3 - m) = 2)
====
