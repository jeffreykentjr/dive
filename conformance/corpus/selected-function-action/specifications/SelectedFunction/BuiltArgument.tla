---- MODULE BuiltArgument ----
\* The comparison builds the function inside the argument that TLC has
\* cached, and the application then reads a Boolean. dive enumerates the body.
EXTENDS Integers
VARIABLE x
Use(r) == r = r /\ r.a[1]
Init == x = 0
Next == Use([a |-> [k \in {1, 2} |-> k = k \/ x = x]]) /\ x' = 1 - x
Inv == x \in 0..2
====
