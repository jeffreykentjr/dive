---- MODULE ChainedConstant ----
EXTENDS Naturals, ChainedZero
E == 4
H == 0
VARIABLE x
\* H has the body of B (1), and a use of B is E (4). TLC reads 1 for both.
Init == x \in 1..(H + 10 * B)
Next == UNCHANGED x
====
