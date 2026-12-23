---- MODULE TlcOpsViolation ----
EXTENDS Integers, TLC
(* The mutant: the invariant fails in the third state. *)
VARIABLES x, f
TypeOK == x \in 0..2 /\ f \in [{"a", "b"} -> 0..2]
Init == x = 0 /\ f = ("a" :> 0 @@ "b" :> 0)
Next == /\ x < 2
        /\ Assert(x < 2, "bound")
        /\ PrintT(<<"x", x, f>>)
        /\ x' = x + 1
        /\ f' = Print(<<"f", f>>, "a" :> x' @@ f)
Inv == ("b" :> 0 @@ f)["a"] < 2
====
