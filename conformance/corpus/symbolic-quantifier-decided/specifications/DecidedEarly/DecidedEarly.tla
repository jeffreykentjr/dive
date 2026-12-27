---- MODULE DecidedEarly ----
\* Quantifiers with an element where the body has no value (D-083).
EXTENDS Integers
VARIABLES x, y

TypeOK == x \in 0..1 /\ y \in 0..1
Init == x = 0 /\ y = 0
Flip == x' = 1 - x /\ y' = y

\* 2 at 0, 3 at 1 and no value at 3.
Ratio(m) == 6 \div (3 - m)
S == {0, 1, 3}

\* FALSE at 1, so FALSE whatever it is at 3. TLC walks a guard while x' or y'
\* is still to be assigned, and there it reads 0, then 3, then 1.
Forall == (\A m \in S : Ratio(m) = 2) /\ Flip
Middle == x' = 1 - x /\ (\A m \in S : Ratio(m) = 2) /\ y' = y
\* No value at 1 and FALSE at 3: TLC stops at 3.
Skipped == (\A m \in S : 6 \div (m - 1) # 3) /\ Flip

\* No element with a value decides these.
OpenForall == (\A m \in S : Ratio(m) > 1) /\ Flip
OpenExists == Flip /\ (\E m \in S : Ratio(m) = 5)

\* A walked \E gives a step for each element, so every one is read.
Exists == (\E m \in S : Ratio(m) = 3) /\ Flip
\* With every variable assigned, \E is one value: TRUE at 1.
ExistsLast == Flip /\ (\E m \in S : Ratio(m) = 3)
====
