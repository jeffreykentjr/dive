---- MODULE MultiBoundExists ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == (~(\E a \in {y \in {1} : x > 5}, b \in {Head(<<>>)} : TRUE)) /\ x < 2 /\ x' = x + 1
Inv == x < 9
====
