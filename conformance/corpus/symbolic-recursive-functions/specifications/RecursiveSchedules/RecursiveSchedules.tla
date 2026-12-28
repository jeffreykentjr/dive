---- MODULE RecursiveSchedules ----
EXTENDS Integers, FiniteSets, Sequences
(* The permutations of a set that depends on the state, as a scheduler
   takes them. *)
CONSTANT Client
VARIABLES vPool, vSched
PermSeqs(S) ==
  LET perms[ss \in SUBSET S] ==
       IF ss = {} THEN { << >> }
       ELSE LET ps == [ x \in ss |->
                        { Append(sq,x) : sq \in perms[ss \ {x}] } ]
            IN  UNION { ps[x] : x \in ss }
  IN  perms[S]
Range(s) == {s[i] : i \in 1..Len(s)}
Init == vPool = {} /\ vSched = << >>
Next == \/ /\ vSched = << >>
           /\ \E S \in SUBSET Client : vPool' = S
           /\ UNCHANGED vSched
        \/ /\ vPool # {}
           /\ \E sq \in PermSeqs(vPool) : vSched' = vSched \o sq
           /\ vPool' = {}
        \/ /\ vSched # << >>
           /\ vSched' = Tail(vSched)
           /\ UNCHANGED vPool
Inv == vPool \cap Range(vSched) = {}
====
