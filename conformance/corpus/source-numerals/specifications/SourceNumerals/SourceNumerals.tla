---- MODULE SourceNumerals ----
VARIABLE x
ASSUME \h1F = 31 /\ \o037 = \B11111
TypeOK == x \in {\H001f, \b1}
Init == x = \O37
Next == x' = 1
Check == x = 31
====
