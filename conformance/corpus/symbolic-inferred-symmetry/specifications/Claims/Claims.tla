---- MODULE Claims ----
\* Processes take turns. No invariant bounds the variables, so the layout is
\* inferred: process names appear in a scalar, in records and in a sequence.
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANTS P, none
VARIABLES log, owner, sent
Init == log = <<>> /\ owner = none /\ sent = {}
Claim(p) == /\ owner = none
            /\ Len(log) < 3
            /\ owner' = p
            /\ log' = Append(log, p)
            /\ UNCHANGED sent
\* No value for `log[Len(log)]` in states that no behavior reaches.
Release == /\ owner # none
           /\ log[Len(log)] = owner
           /\ owner' = none
           /\ sent' = sent \cup {[from |-> owner, turn |-> Len(log)]}
           /\ UNCHANGED log
Rotate == /\ Len(log) = 3
          /\ owner = none
          /\ log' = Tail(log)
          /\ UNCHANGED <<owner, sent>>
Step == Release \/ \E p \in P : Claim(p)
Next == Step \/ Rotate
Short == Len(log) <= 3
Held == owner # none => log[Len(log)] = owner
Known == \A m \in sent : m.from \in P /\ m.turn \in 1..3
\* Violated once two processes have released the same turn.
Alone == \A m, n \in sent : m.turn = n.turn => m = n
Sym == Permutations(P)
====
