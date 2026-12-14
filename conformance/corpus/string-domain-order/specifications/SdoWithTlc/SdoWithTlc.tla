---- MODULE SdoWithTlc ----
EXTENDS Naturals, TLC
VARIABLES f
Init == f = [k \in {"q", "p", "r"} |-> 0]
Next == \E k \in DOMAIN f : f' = [f EXCEPT ![k] = 1 - @]
Inv == IF f["q"] = 1 THEN f["zz"] = 0 ELSE TRUE
====
