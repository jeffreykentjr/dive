---- MODULE StringTargetConstant ----
\* K <- Op, where Op also has a value in the module that defines it.
EXTENDS StringTargetConstantBase
CONSTANT K
VARIABLE x
Init == x = <<K, Op, B>>
Next == x' = x
Inv == x # <<21, 21, 21>>
====
