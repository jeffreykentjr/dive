---- MODULE MixedOffer ----
VARIABLE dealer
Offers == {{"a", "b"}}
Init == dealer = {"a", "b"}
Next == dealer' = {{}}
TypeOK == dealer \in Offers \/ dealer = {}
====
