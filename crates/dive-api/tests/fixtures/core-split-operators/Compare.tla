---- MODULE Compare ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Step(P(_,_)) == P(x,2) /\ x' = x+1
Forward(P(_,_)) == Step(P)
Capture(P(_,_)) == LET Check(a) == P(x,a) /\ x' = x+1 IN Check(2)
Direct == Step(<)
Nested == Capture(<)
Indirect == Forward(<)
OK == x <= 2
Low == x < 2
====
