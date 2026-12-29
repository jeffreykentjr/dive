---- MODULE Cells ----
\* The behavior is the specification of an instance. Two instances of one module
\* bind its variables the other way round.
EXTENDS Naturals
VARIABLES a, b
Zero(x) == x = 0
Small(x) == x \in 0..1
Plus(x, y) == y = x + 1
Two == 1 + 1
One == INSTANCE Cell WITH low <- b, high <- a, Limit <- Two, Start <- Zero, Raised <- Plus
Other == INSTANCE Cell WITH low <- a, high <- b, Limit <- Two, Start <- Small, Raised <- Plus
OneSpec == One!Spec
OtherSpec == Other!Spec
TypeOK == a \in 0..2 /\ b \in 0..2
Bounded == One!Bounded
\* Holds of One, whose steps never lower a, and is violated by Other.
Grows == [][a' >= a]_<<a, b>>
\* Violated by both in one state, the last one.
Room == a + b < 4
====
