---- MODULE Shapes ----
\* Primes of parameters and LET values in one shape for each configuration.
\* Read in the current state instead, each gives another set of states.
EXTENDS Naturals
VARIABLES x, y
C == INSTANCE Later WITH v <- x * 1
Later(a) == a'
Same(b) == b * 1
Primed(Op(_), a) == Op(a)'
Applied(Op(_), a) == Op(a')
\* The parameter has the name of the one it is passed to.
Flipped(a) == Later((a + 1) % 2)
Sum(a, b) == Later(a + b) % 2
Kept(a, b) == UNCHANGED <<a, <<b>>>>
Swap(a, b) == a' = b /\ b' = a
\* `i` is also bound where this is used.
Picks(k) == \E i \in 0..1 : k' = i /\ y' = i
Init == x = 0 /\ y = 0
Differ == x = 0 /\ y = 1
Turn == x' = (x + 1) % 2
Product == Turn /\ LET v == x * 1 IN y' = v'
ProductArgument == Turn /\ y' = Later(x * 1)
Nested == Turn /\ LET a == x IN LET b == a * 1 IN y' = b'
Shadowed == Turn /\ y' = Flipped(x)
Mixed == Turn /\ y' = Sum(x, x * 2)
Pair == Kept(y, x) \/ (x' = 1 /\ y' = 1)
Swapped == Swap(x, y)
Passed == Turn /\ y' = Primed(Same, x)
PassedPrime == Turn /\ y' = Applied(Same, x)
Captured == Turn /\ \E i \in 0..1 : i = x /\ Picks(x * 1)
InstanceVariable == Turn /\ y' = C!Next
TypeOK == x \in 0..1 /\ y \in 0..1
Apart == ~(x = 1 /\ y = 1)
Still == x = 0
====
