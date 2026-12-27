---- MODULE PrimedArguments ----
\* An operator argument that contains a prime, read through a LET value, a
\* RECURSIVE operator or a nested recursive definition (#2508). Each step named
\* Taken violates Inv; each step named Not is never taken.
EXTENDS Integers
VARIABLES x, y

LetValue(p, k) == LET v == p + 1 IN x' \in 0..2 /\ v = k
LetQuery(p) == LET v == p IN ENABLED (x' \in 0..2 /\ v = 2)

RECURSIVE Query(_, _), Action(_, _)
Query(n, p) == IF n = 0 THEN ENABLED (x' = 1 /\ p = 1) ELSE Query(n - 1, p)
Action(n, p) == IF n = 0 THEN ENABLED p ELSE Action(n - 1, p)

Captured(p) ==
  LET RECURSIVE L(_)
      L(n) == IF n = 0 THEN ENABLED (x' = 1 /\ p = 1) ELSE L(n - 1)
  IN  L(2)
CapturedAction(p) ==
  LET f[n \in 0..2] == IF n = 0 THEN ENABLED (p /\ x' > 1) ELSE f[n - 1]
  IN  f[2]

\* A bound name keeps the value it was given outside the query.
Bound(p) == \E e \in {p} : ENABLED (x' = 1 /\ e = 1)

Init == x = 0 /\ y = 0
Inv == y = 0

LetTaken == LetValue(x', 3) /\ y' = 1
LetNot == LetValue(x', 4) /\ y' = 1
LetEnabledTaken == x' = 5 /\ LetQuery(x') /\ y' = 1
LetEnabledNot == x' = 5 /\ ~LetQuery(x') /\ y' = 1
RecursiveTaken == x' = 5 /\ Query(2, x') /\ y' = 1
RecursiveNot == x' = 5 /\ ~Query(2, x') /\ y' = 1
CapturedTaken == x' = 5 /\ Captured(x') /\ y' = 1
CapturedNot == x' = 5 /\ ~Captured(x') /\ y' = 1
ActionTaken == x' = 5 /\ Action(2, x' = 1) /\ y' = 1
ActionNot == x' = 5 /\ Action(2, x' = 1 /\ x' = 2) /\ y' = 1
CapturedActionTaken == x' = 5 /\ CapturedAction(x' \in 0..2) /\ y' = 1
CapturedActionNot == x' = 5 /\ CapturedAction(x' \in 0..1) /\ y' = 1
BoundTaken == x' = 5 /\ ~Bound(x') /\ y' = 1
BoundNot == x' = 5 /\ Bound(x') /\ y' = 1
====
