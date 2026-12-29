---- MODULE Renamed ----
VARIABLE x
I == INSTANCE Inner WITH v <- x
Init == x = 0
Next == UNCHANGED x
Passed == []<>I!Passed
NotPassed == []<>(~I!Passed)
Named == []<>I!Named
NotNamed == []<>(~I!Named)
Direct == []<>I!Direct
====
