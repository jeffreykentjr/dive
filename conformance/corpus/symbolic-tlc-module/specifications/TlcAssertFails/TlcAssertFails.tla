---- MODULE TlcAssertFails ----
EXTENDS Integers, TLC
(* The assertion fails in the second state: TLC stops. *)
VARIABLES x, f
TypeOK == x \in 0..2 /\ f \in [{"a", "b"} -> 0..2]
Init == x = 0 /\ f = ("a" :> 0 @@ "b" :> 0)
Next == /\ x < 2
        /\ Assert(x < 1, "bound")
        /\ PrintT(<<"x", x, f>>)
        /\ x' = x + 1
        /\ f' = Print(<<"f", f>>, "a" :> x' @@ f)
Inv == f["a"] = x
====
