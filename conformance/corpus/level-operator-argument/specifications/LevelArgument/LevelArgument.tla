---- MODULE LevelArgument ----
EXTENDS Naturals, TLC
CONSTANT C
VARIABLE x
ApplyTo(F(_), k) == F(k)
Early(k) == TLCGet("level") < 3
Positive(k) == TLCGet("level") > 0
Soon == ApplyTo(Early, 1)
On == ApplyTo(Positive, 1)
Behind == On
Init == x = 0
Step == x' = (x + 1) % 3
NextConstant == C /\ Step
NextNamed == On /\ Step
Small == x < 2
====
