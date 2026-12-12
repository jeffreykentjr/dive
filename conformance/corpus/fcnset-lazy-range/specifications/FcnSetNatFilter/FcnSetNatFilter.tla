---- MODULE FcnSetNatFilter ----
EXTENDS Naturals
VARIABLE c
\* Membership in a set of functions whose range is a filter of Nat (#1740).
\* TLC keeps the range lazy and tests each value against it.
Init == c = [j \in {"a", "b"} |-> 0]
Next == \/ \E j \in {"a", "b"} : c[j] < 3 /\ c' = [c EXCEPT ![j] = c[j] + 1]
        \/ UNCHANGED c
Inv == c \in [{"a", "b"} -> {n \in Nat : n <= 3}]
NotInv == c \notin [{"a", "b"} -> {n \in Nat : n > 3}]
OtherDomain == c \notin [{"a"} -> {n \in Nat : n <= 3}]
Nested == [k \in {1, 2} |-> c] \in [{1, 2} -> [{"a", "b"} -> {n \in Nat : n <= 3}]]
====
