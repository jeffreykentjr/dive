---- MODULE UnionForms ----
\* `UNION` of written sets, of a map, of a set of sets and of a state's set.
EXTENDS Naturals
VARIABLES seen, groups, last

Node == 0..3
Pairs == {{0, 1}, {1, 2}}
Both == UNION Pairs
Messages == UNION {[kind : {"a"}, src : {0, 1}], [kind : {"b"}, src : {1}]}
Near(k) == {k, k + 1}

TypeInvariant ==
    /\ seen \in SUBSET Node
    /\ groups \in SUBSET Pairs
    /\ last \in Node

Init ==
    /\ seen = {}
    /\ groups = {}
    /\ last \in Both

Next ==
    \/ \E x \in UNION {Near(k) : k \in seen \cup {last}} :
          /\ x <= 3
          /\ seen' = UNION {seen, {x}}
          /\ groups' = groups
          /\ last' = x
    \/ \E g \in Pairs :
          /\ groups' = groups \cup {g}
          /\ last' \in UNION {g, {last}}
          /\ seen' = seen
    \/ /\ groups # {}
       /\ seen' = UNION groups
       /\ UNCHANGED <<groups, last>>

Holds ==
    /\ UNION groups \subseteq Both
    /\ UNION {} = {}
    /\ UNION SUBSET seen = seen
    /\ UNION {{y} : y \in seen} = seen
    /\ UNION {g \in groups : last \in g} \subseteq UNION groups
    /\ [kind |-> "b", src |-> 1] \in Messages

\* Violated once both pairs are joined.
Fails == UNION groups # {0, 1, 2}

\* Violated once 3 is reached through the map.
MapFails == 3 \notin UNION {Near(k) : k \in seen}
====
