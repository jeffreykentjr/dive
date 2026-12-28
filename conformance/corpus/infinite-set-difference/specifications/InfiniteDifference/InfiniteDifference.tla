---- MODULE InfiniteDifference ----
EXTENDS Integers, Sequences, FiniteSets

\* Type invariants over the difference of an infinite set, alone and inside
\* a larger set. Each one holds while x > 0 and fails at x = 0.

CONSTANT Low
VARIABLE x

Ts == Nat \ {0}
In(v, S) == v \in S

Init == x = 3
Next == x > Low /\ x' = x - 1

InDifference     == x \in Ts
InInline         == x \in Nat \ {0}
InRecord         == [a |-> x] \in [a : Ts]
InRecordUnion    == [a |-> x] \in [a : Ts] \cup [b : Ts]
IsSubset         == {x, 5} \subseteq Ts
InPowerset       == {x, 5} \in SUBSET Ts
InFunctionSet    == [i \in 1..2 |-> x + i - 1] \in [1..2 -> Ts]
InFunctionOfSets == [i \in 1..2 |-> {x}] \in [1..2 -> SUBSET Ts]
InSeq            == <<5, x>> \in Seq(Ts)
InUnion          == x \in Ts \cup {-1}
InProduct        == <<5, x>> \in Ts \X Ts
ForAll           == \A k \in {x} : k \in Ts
RecordsSubset    == {[a |-> x]} \subseteq [a : Ts]
InArgument       == In([a |-> x], [a : Ts])
InLet            == LET T == Nat \ {0} IN [a |-> x] \in [a : T]
InIntRecord      == [a |-> x] \in [a : Int \ {0}]
InTwice          == [a |-> x] \in [a : (Nat \ {0}) \ {9}]
InIntersection   == x \in Ts \cap Nat
InNonemptySeq    == [a |-> SubSeq(<<7, 7, 7>>, 1, x)] \in [a : Seq(Nat) \ {<<>>}]
InNonemptySets   == [a |-> 1..x] \in [a : (SUBSET Nat) \ {{}}]
NotInRemoved     == [a |-> x] \notin [a : Nat \ Ts]
InNegative       == [a |-> -x] \in [a : Int \ Nat]
InRecordOfUnion  == [a |-> x] \in [a : Ts \cup {-1}]
InNested         == [a |-> {[b |-> x]}] \in [a : SUBSET ([b : Ts] \cup [c : Ts])]
Infinite         == IsFiniteSet(Nat \ {x}) = (x = 0)
====
