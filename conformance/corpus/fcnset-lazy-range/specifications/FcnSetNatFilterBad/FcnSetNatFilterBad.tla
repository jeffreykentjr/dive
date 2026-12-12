---- MODULE FcnSetNatFilterBad ----
EXTENDS Naturals
VARIABLE c
\* The invariant of issue 1740, false once a value passes the filter's bound.
Init == c = [j \in {"a"} |-> 0]
Next == c["a"] < 9 /\ c' = [c EXCEPT !["a"] = c["a"] + 1]
Inv == c \in [{"a"} -> {n \in Nat : n <= 5}]
====
