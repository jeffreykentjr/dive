---- MODULE RecordApply ----
EXTENDS Naturals
(* A record is a function on its field names. *)
VARIABLES x, r, f
TypeOK == x \in {0, 1} /\ r \in [a : {0, 1}, b : {0}] /\ f \in {"a", "b"}
Init == x = 0 /\ r = [a |-> 0, b |-> 0] /\ f = "a"
Next == \/ x' = 1 - x /\ r' = [a |-> x', b |-> 0] /\ UNCHANGED f
        \/ f' = (IF f = "a" THEN "b" ELSE "a") /\ UNCHANGED <<x, r>>
Inv == /\ [a |-> x]["a"] = x
       /\ r["a"] = r.a
       /\ r[f] \in {0, 1}
====
