---- MODULE Captured ----
EXTENDS Naturals
VARIABLE x
I == INSTANCE Candidates WITH v <- x
Init == x = 1
Next == UNCHANGED x
Let == []<>I!InLet
NotLet == []<>(~I!InLet)
Argument == []<>I!InArgument
NotArgument == []<>(~I!InArgument)
====
