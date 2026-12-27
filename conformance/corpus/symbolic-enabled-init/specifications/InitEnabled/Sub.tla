---- MODULE Sub ----
VARIABLES x, y
Take(p) == ENABLED (x' = 1 /\ y' = 0 /\ p = 1)
Can == ENABLED (x' = 1 /\ y' = 0 /\ x = 1)
====
