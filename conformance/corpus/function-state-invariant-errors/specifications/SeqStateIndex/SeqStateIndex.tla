---- MODULE SeqStateIndex ----
\* An invariant indexes a sequence-valued state variable past its end (#1769).
EXTENDS Naturals, Sequences
VARIABLES x, s
Init == x = 0 /\ s = <<0, 0>>
Next == x' = (x + 1) % 4 /\ s' = Append(Tail(s), x)
Small == s[x + 1] \in 0..3
====
