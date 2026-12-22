---- MODULE EmptyEffectWitnesses ----
EXTENDS TLC
CONSTANT S
VARIABLE x, f
TypeOK == x \in S /\ f \in [S -> BOOLEAN]
Init == x \in S /\ f \in [S -> BOOLEAN]
Next == \/ \E s \in S : f[s] /\ UNCHANGED <<x, f>>
        \/ (\A s \in S : ~f[s]) /\ UNCHANGED <<x, f>>
Sym == Permutations(S)
====
