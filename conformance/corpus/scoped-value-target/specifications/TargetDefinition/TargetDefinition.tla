---- MODULE TargetDefinition ----
\* H <- Op, where Op also has a value in the module that defines it.
EXTENDS TargetDefinitionBase
H == 0
VARIABLE x
Init == x = <<H, Op, B>>
Next == x' = x
Inv == <<x[1], x[3]>> # <<1, 21>>
====
