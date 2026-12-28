---- MODULE RecursiveUndefinedArgument ----
EXTENDS Integers
(* An operator that never reads its argument, which has no value in one
   state. *)
VARIABLE vStep
TypeOK == vStep \in 0..3
Init == vStep \in {1, 3}
Next == /\ vStep' = (vStep + 1) % 4
        /\ LET f[n \in Int] ==
                 IF n = 3 THEN 6 \div (vStep - 3)
                 ELSE IF n <= 0 THEN vStep
                 ELSE f[n - 1]
               Unread(left, right) == IF vStep > 3 THEN right = right ELSE TRUE
           IN  Unread(f[3], f[3])
Inv == TRUE
====
