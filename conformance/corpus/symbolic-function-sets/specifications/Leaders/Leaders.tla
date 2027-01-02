---- MODULE Leaders ----
\* Brokers lead partitions. `Init` takes the first assignment of a set of
\* functions in which every partition has one leader, and no broker leads two
\* more than another. An election takes any function on the live brokers that
\* a filter keeps, so the domain of the functions depends on the state.
EXTENDS Integers, FiniteSets
CONSTANTS Brokers, Partitions, Apart
VARIABLES leads, live, votes

Even(m) ==
    /\ \A p \in Partitions : Cardinality({b \in Brokers : p \in m[b]}) = 1
    /\ \A a, b \in Brokers : Cardinality(m[a]) - Cardinality(m[b]) \in -1..1

Votes == {f \in [live -> Partitions] :
            /\ \A b \in live : f[b] >= b
            /\ Apart => \A a, b \in live : a # b => f[a] # f[b]}

TypeOK ==
    /\ leads \in [Brokers -> SUBSET Partitions]
    /\ live \in SUBSET Brokers
    /\ votes \in SUBSET Partitions

Init ==
    /\ leads = CHOOSE m \in [Brokers -> SUBSET Partitions] : Even(m)
    /\ live = Brokers
    /\ votes = {}

Crash(b) ==
    /\ b \in live
    /\ live' = live \ {b}
    /\ votes' = {}
    /\ UNCHANGED leads

Elect ==
    /\ votes = {}
    /\ \E m \in Votes : votes' = {m[b] : b \in live}
    /\ UNCHANGED <<leads, live>>

Next == Elect \/ \E b \in Brokers : Crash(b)

Led == UNION {leads[b] : b \in Brokers} = Partitions

\* Distinct votes, one from each live broker.
Counted == votes = {} \/ Cardinality(votes) = Cardinality(live)
====
