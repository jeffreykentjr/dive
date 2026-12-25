---- MODULE TargetConstant ----
\* K <- Op, where Op also has a value in the module that defines it.
EXTENDS TargetConstantBase
CONSTANT K
VARIABLE x
Init == x = <<K, Op, B>>
Next == x' = x
Inv == <<x[1], x[3]>> # <<1, 21>>
====
