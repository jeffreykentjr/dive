---- MODULE OverrideChained ----
EXTENDS Naturals, ChainBase
E(a) == a + 4
H(a) == a
VARIABLE x
TypeOK == x \in 0..7
Safe == x # 1
Init == x = 0
Next == x' = H(x) % 8
====
