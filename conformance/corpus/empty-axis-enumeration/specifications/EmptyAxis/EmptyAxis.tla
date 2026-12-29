---- MODULE EmptyAxis ----
\* A set with an empty axis beside one that TLC cannot list, or that is not a
\* set. TLC reads the axes from the left and stops at the empty one.
EXTENDS Integers, FiniteSets, Sequences
VARIABLE x
Low == {k \in 0..2 : k < x}
F == [({} \X {x, TRUE}) -> Nat]
Init == x = 0
Next == x < 1 /\ x' = x + 1

FunctionsAfter == ~(\A q \in (Low \X [{0} -> Int]) : x = 1)
FunctionsBefore == \E q \in ([{x} -> Int] \X Low) : TRUE
IntegersBefore == \E q \in (Int \X Low) : TRUE
SubsetsBefore == \E q \in ((SUBSET Int) \X Low) : TRUE
SequencesBefore == \E q \in (Seq({x}) \X Low) : TRUE
NumberAfter == \E q \in (Low \X 7) : TRUE
NumberBefore == \E q \in (7 \X Low) : TRUE
NumberBetween == \E q \in ({x} \X Low \X 7) : TRUE
RecordsBefore == \E q \in [a : [{x} -> Int], b : Low] : TRUE
RecordsAfter == \E q \in [a : Low, b : 7] : TRUE
EmptyRange == \E q \in [Int -> Low] : TRUE
EmptyDomain == \E q \in [Low -> Int] : DOMAIN q = {}
Size == Cardinality([{x} -> Int] \X Low) = x
RecordSize == Cardinality([a : Low, b : Int]) = x
Compared == (Low \X Int) = {}
Mapped == {1 : q \in (Low \X [{0} -> Int])} = {1}
Filled == x = 0 => \A q \in (Low \X 7) : FALSE
LazyClaim == ~(F = {}) => x = 0

\* No step where the product is empty.
Step == \/ Next
        \/ \E q \in (Low \X 7) : x' = 5
====
