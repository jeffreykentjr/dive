---- MODULE LetMember ----
EXTENDS Integers, Sequences
\* An infinite set whose definition names its parts with LET. An entry may
\* carry the plain entries before it, as a log that is merged into another.
VARIABLE log
Entry == LET Plain == [kind : {"put"}, at : Nat] \cup [kind : {"stop"}]
             Plains == Seq(Plain)
         IN Plain \cup [kind : {"merge"}, before : Plains]
\* The same with an operator, a shadowed name and no merge.
Upto(n) == LET At(S) == [kind : {"put"}, at : S]
               Set == LET Set == At(0..n) IN Set \cup [kind : {"stop"}]
           IN Seq(Set)
Put == [kind |-> "put", at |-> Len(log)]
Stop == [kind |-> "stop"]
Merge == [kind |-> "merge", before |-> log]
Init == log = <<>>
Next == \/ log = <<>> /\ log' = <<[kind |-> "put", at |-> 0]>>
        \/ Len(log) = 1 /\ log' = Append(log, [kind |-> "stop"])
        \/ Len(log) = 2 /\ log' = <<>>
Member == /\ log \in Seq(Entry)
          /\ <<Merge>> \in Seq(Entry)
          /\ [kind |-> "merge", before |-> <<Merge>>] \notin Entry
          /\ [kind |-> "put", at |-> 0 - Len(log)] \in Entry <=> log = <<>>
          /\ log \in Upto(0)
          /\ log \in Upto(-1) <=> log = <<>>
          /\ LET All == LET S == Entry IN Seq(S) IN log \in All
OnlyPuts == log \in LET Puts == [kind : {"put"}, at : Nat] IN Seq(Puts)
====
