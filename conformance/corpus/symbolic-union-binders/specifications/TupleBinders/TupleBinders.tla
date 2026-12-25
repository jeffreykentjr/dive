---- MODULE TupleBinders ----
\* Tuple patterns in every binder.
EXTENDS Naturals
VARIABLES pairs, mark, x

S == {1, 2} \X {0, 1}
Triples == {<<1, 2, 3>>, <<2, 2, 1>>}
Zero == [<<a, b>> \in S |-> 0]
Sum[<<a, b>> \in S] == a + b

TypeInvariant ==
    /\ pairs \in SUBSET S
    /\ mark \in [S -> 0..1]
    /\ x \in 0..5

Init ==
    /\ pairs = {}
    /\ mark = Zero
    /\ \E <<a, b>> \in {<<1, 0>>, <<2, 0>>} : x = a + b

Next ==
    \/ \E <<a, b>> \in S :
          /\ <<a, b>> \notin pairs
          /\ pairs' = pairs \cup {<<a, b>>}
          /\ mark' = [mark EXCEPT ![<<a, b>>] = 1]
          /\ x' = Sum[<<a, b>>]
    \/ \E <<a, b>> \in pairs, c \in {0, 1} :
          /\ b = c
          /\ pairs' = pairs \ {<<a, b>>}
          /\ x' = a + c
          /\ mark' = mark
    \/ \E <<a, b, c>> \in Triples :
          /\ x = a
          /\ x' = c
          /\ UNCHANGED <<pairs, mark>>

Holds ==
    /\ \A <<a, b>> \in pairs : mark[<<a, b>>] = 1
    /\ {<<a, b>> \in pairs : b = 1} \subseteq pairs
    /\ {a + b : <<a, b>> \in pairs} \subseteq 1..3
    /\ (CHOOSE <<a, b>> \in S : a = 2) = <<2, 0>>
    /\ [<<a, b>> \in S |-> a + b][<<2, 1>>] = 3

\* Violated once a pair of 2 and 1 is taken.
Fails == ~ \E <<a, b>> \in pairs : a = 2 /\ b = 1
====
