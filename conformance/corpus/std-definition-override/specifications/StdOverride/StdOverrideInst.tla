---- MODULE StdOverrideInst ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 4
I == INSTANCE StdOverrideInstInner WITH Values <- Nat
Inv == I!Ok(x)
====
