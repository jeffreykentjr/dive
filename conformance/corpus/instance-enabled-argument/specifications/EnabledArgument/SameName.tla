---- MODULE SameName ----
VARIABLE v
I == INSTANCE Inner
Init == v = 0
Next == UNCHANGED v
Passed == []<>I!Passed
NotPassed == []<>(~I!Passed)
Named == []<>I!Named
NotNamed == []<>(~I!Named)
====
