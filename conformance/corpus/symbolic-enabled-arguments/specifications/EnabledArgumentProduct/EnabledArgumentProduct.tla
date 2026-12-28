---- MODULE EnabledArgumentProduct ----
EXTENDS Integers
(* SANY gives Next1 the constant level: its Naturals module defines a*b as
   TRUE. Next1 still reads the x' of the ENABLED it is used in. *)
VARIABLES x, y
Next1 == x' * 1
Op(p) == ENABLED (x' = 1 /\ p = 1)
Forms ==
    /\ Op(Next1)
    /\ LET v == Next1 IN ENABLED (x' = 1 /\ v = 1)
Init == x = 0 /\ y = 0
Next == x' = 5 /\ y' = IF Forms THEN 1 ELSE 2
Inv == y # 2
====
