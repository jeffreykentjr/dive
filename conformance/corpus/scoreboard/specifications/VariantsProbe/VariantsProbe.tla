---- MODULE VariantsProbe ----
EXTENDS Naturals, Variants
VARIABLE x
TypeInvariant == x \in 0..3
Init == x = 0
Next == x < 3 /\ x' = VariantGetUnsafe("A", Variant("A", x + 1))
Inv == x # 2
====
