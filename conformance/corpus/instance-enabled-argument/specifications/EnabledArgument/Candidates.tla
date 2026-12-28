---- MODULE Candidates ----
EXTENDS Naturals
VARIABLE v
Act(e) == v' \in 0..2 /\ v' # e
InLet == ENABLED (LET z == v' IN v' \in 0..2 /\ v' # z)
InArgument == ENABLED Act(v')
====
