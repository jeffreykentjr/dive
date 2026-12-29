---- MODULE Carry ----
\* Steps made of two actions, whose second reads the state between them.
EXTENDS Naturals, TLC
ASSUME TLCGet("-Dtlc2.tool.impl.Tool.cdot") = "true"
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0
Step(n) == x' = x + n /\ y' = y
Carry(n, top) == Step(n) \cdot (top > 3 /\ x' = top - 4 /\ y' = (y + 1) % 3)
Next == \/ x < 3 /\ Step(1)
        \/ \E n \in 1..2 : Carry(n, x)
        \/ LET above == x + 1
           IN  Step(2) \cdot (above = 4 /\ x' = 0 /\ y' = y)
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
Small == x \in 0..3 /\ y \in 0..2
Once == y # 2
Passes == []<>(x = 1)
Carries == []<>(y = 1)
\* A composition inside another, second actions with several steps, first
\* actions with a guard, and one `LET` value read in two states.
Deep == \/ Next
        \/ (Step(1) \cdot Step(1)) \cdot (x = 3 /\ x' \in 4..5 /\ y' = x)
        \/ (x = 2 /\ Step(2)) \cdot (x' = x + 1 /\ y' = y)
        \/ (x = 2 /\ Step(1)) \cdot Step(1)
        \/ LET next == x + 1
           IN  (x' \in 2..3 /\ y' = 0) \cdot (x' = (IF next = 4 THEN 6 ELSE 0) /\ y' = y)
\* A product read in the state between, through an argument and a `LET` value.
\* SANY gives it the level of a constant.
Turn(v) == x' = (IF v = 4 THEN 0 ELSE v) /\ y' = y
Scaled == \/ Next
          \/ (x < 3 /\ Step(1)) \cdot Turn(x * 2)
          \/ LET square == x * x
             IN  (x < 3 /\ Step(1)) \cdot (x' = square % 6 /\ y' = 0)
Wide == x \in 0..6 /\ y \in 0..3
====
