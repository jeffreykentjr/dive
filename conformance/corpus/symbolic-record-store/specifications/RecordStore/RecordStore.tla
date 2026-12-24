---- MODULE RecordStore ----
EXTENDS Integers
VARIABLE f
Cells == {1, 2}
TypeOK == f \in [Cells -> [a : 0..1, s : SUBSET {1, 2}]]
Init == f = [c \in Cells |-> [a |-> 0, s |-> {}]]
Choose(c) == \E r \in {[a |-> 1, s |-> {c}], [a |-> 0, s |-> {1, 2}]} :
               f' = [f EXCEPT ![c] = r]
Flip(c) == f' = [f EXCEPT ![c] = IF f[c].a = 1 THEN [a |-> 0, s |-> {}]
                                                ELSE [a |-> 1, s |-> {1}]]
Next == \E c \in Cells : Choose(c) \/ Flip(c)
Holds == \A c \in Cells : f[c].a = 1 => f[c].s # {}
====
