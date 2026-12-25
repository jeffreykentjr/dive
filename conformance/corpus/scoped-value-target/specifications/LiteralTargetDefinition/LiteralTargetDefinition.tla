---- MODULE LiteralTargetDefinition ----
\* H <- Op, where Op also has a value in the module that defines it.
EXTENDS LiteralTargetDefinitionBase
H == 0
VARIABLE x
Init == x = <<H, Op, B>>
Next == x' = x
Inv == x # <<21, 21, 21>>
====
