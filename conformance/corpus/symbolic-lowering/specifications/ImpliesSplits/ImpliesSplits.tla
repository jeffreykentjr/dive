---- MODULE ImpliesSplits ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\ (x = 0 => (TRUE \/ TRUE)) /\ x' = x + 1
Inv == x < 9
====
