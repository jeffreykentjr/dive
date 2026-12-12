---- MODULE NatDivTrace ----
EXTENDS Naturals
VARIABLES z, c, s, m
\* Naturals only: negative numbers come from Naturals binary minus, and
\* TLC uses Naturals.Divide (not Integers.Divide) for \div.
\* C: constant operands. S: both operands state-dependent (z = 0).
\* M: constant dividend, state-dependent divisor (the shape of issue 1733).
C == << 7 \div 2, (0 - 7) \div 2, 7 \div (0 - 2), (0 - 7) \div (0 - 2),
        1 \div 2, (0 - 1) \div 2, 1 \div (0 - 2), (0 - 1) \div (0 - 2),
        6 \div (0 - 3), (0 - 6) \div 3, (0 - 6) \div (0 - 3), 0 \div (0 - 2),
        (0 - 2147483647 - 1) \div (0 - 1),
        7 % 2, (0 - 7) % 2, (0 - 1) % 2, (0 - 6) % 3 >>
S == << (z + 7) \div (z + 2), (z - 7) \div (z + 2), (z + 7) \div (z - 2), (z - 7) \div (z - 2),
        (z + 1) \div (z + 2), (z - 1) \div (z + 2), (z + 1) \div (z - 2), (z - 1) \div (z - 2),
        (z + 6) \div (z - 3), (z - 6) \div (z + 3), (z - 6) \div (z - 3), z \div (z - 2),
        (z - 2147483647 - 1) \div (z - 1),
        (z + 7) % (z + 2), (z - 7) % (z + 2), (z - 1) % (z + 2), (z - 6) % (z + 3) >>
M == << 1 \div (z - 2), (0 - 1) \div (z + 2), 7 \div (z - 2), (0 - 7) \div (z + 2) >>
Init == z = 0 /\ c = C /\ s = <<>> /\ m = <<>>
Next == z' = z /\ c' = c /\ s' = S /\ m' = M
\* Violated in the second state, so the trace shows every value TLC computed.
Inv == s = <<>>
====
