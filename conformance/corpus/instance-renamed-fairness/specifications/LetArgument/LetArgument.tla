---- MODULE LetArgument ----
EXTENDS Naturals
VARIABLES x, y
I == INSTANCE Inner WITH x <- y, y <- x
Init == x = 1 /\ y = 1
Next == UNCHANGED <<x, y>>
Spec == Init /\ [][Next]_<<x, y>>
Action == []<>I!Action
State == []<>I!State
Both == []<>I!Both
Nested == []<>I!Nested
Direct == []<>I!Direct
Never == ~Action /\ ~State /\ ~Both /\ ~Nested /\ ~Direct
====
