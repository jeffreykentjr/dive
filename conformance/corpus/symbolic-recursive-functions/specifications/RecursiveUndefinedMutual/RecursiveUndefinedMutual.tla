---- MODULE RecursiveUndefinedMutual ----
EXTENDS Integers
(* Two functions that apply each other. One has no value at an argument the
   other reaches. *)
VARIABLE vStep
f[n \in 0..3] ==
  IF n = 1 THEN 1 \div (n - 1)
  ELSE IF n = 0 THEN 1
  ELSE LET h[m \in 0..3] == IF m = 0 THEN 2 ELSE f[m - 1] IN h[n - 1]
TypeOK == vStep \in 0..3
Init == vStep = 0
Next == vStep' = (vStep + 1) % 4
Inv == f[vStep] # 9
====
