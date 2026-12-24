---- MODULE TlcOps ----
EXTENDS Integers, TLC
(* The function constructors, and Assert and printing that do not stop. *)
VARIABLES x, f
TypeOK == x \in 0..2 /\ f \in [{"a", "b"} -> 0..2]
Init == x = 0 /\ f = ("a" :> 0 @@ "b" :> 0)
Next == /\ x < 2
        /\ Assert(x < 2, "bound")
        /\ PrintT(<<"x", x, f>>)
        /\ x' = x + 1
        /\ f' = Print(<<"f", f>>, "a" :> x' @@ f)
Inv == /\ f["a"] = x
       /\ DOMAIN f = {"a", "b"}
       /\ DOMAIN ("c" :> x) = {"c"}
       /\ (1 :> x) = <<x>>
       /\ (2 :> x @@ 1 :> 0) = <<0, x>>
       /\ ("a" :> x @@ [b |-> 1]) = [a |-> x, b |-> 1]
       /\ ([a |-> x] @@ [a |-> 2, b |-> 1]).a = x
       /\ ([a |-> x] @@ [b |-> 1]) \in [a : 0..2, b : {1}]
       /\ (<<x>> @@ <<2, 1>>) = <<x, 1>>
====
