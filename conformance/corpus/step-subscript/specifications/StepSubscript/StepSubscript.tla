---- MODULE StepSubscript ----
\* A step formula whose subscript has no value on some step (#2761). TLC gives
\* `<<A>>_v` under a temporal operator its own atom and reads `v` before `A`.
\* It evaluates `[A]_v`, and an `<<A>>_v` that is an argument, whole: `A` is
\* first, and `v` is read only if `A` does not decide.
EXTENDS Integers, Sequences
VARIABLES q, n
h == Head(q)
Seven == Len(q)' = 7
Short == Len(q)' < 7

Empty == q = <<>> /\ n = 0
Count == q' = q /\ n' = 1 - n
Same == q' = q /\ n' = n
Flip == q' = (IF q = <<>> THEN <<1>> ELSE <<>>) /\ n' = n

Counting == Empty /\ [][Count]_<<q, n>> /\ WF_<<q, n>>(Count)
Resting == Empty /\ [][Same]_<<q, n>>
Flipping == Empty /\ [][Flip]_<<q, n>> /\ WF_<<q, n>>(Flip)

Rarely(F) == ~[]<>F

FalseAction == ~[]<><<Seven>>_h
FalseOften == []<><<Seven>>_h
FalseArgument == Rarely(<<Seven>>_h)
KeptSubscript == ~[]<><<Head(q)' = 1>>_q
FalseBox == <>[][Seven]_h
TrueBox == ~<>[][Short]_h
====
