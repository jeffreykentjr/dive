---- MODULE EnabledReadsDropped ----
\* Strong fairness on Go2, whose enabledness reads c, which DropC drops. Every
\* representative under DropC has c = 0, where Go2 is enabled, so TLC reports
\* success; from the initial state with c = 1, x never becomes 1.
EXTENDS Naturals
CONSTANT Starts
VARIABLES x, c, z, w
vars == <<x, c, z, w>>
Init == x = 0 /\ c \in Starts /\ z = 0 /\ w = 0
Tick == x' = x /\ c' = c /\ z' = 1 - z /\ w' = 1 - w
Go == x = 0 /\ x' = 1 /\ c' = c /\ z' = 1 - z /\ w' = 1 - w
Go2 == c = 0 /\ Go
Spec == Init /\ [][Tick \/ Go]_vars /\ WF_vars(Tick) /\ SF_vars(Go2)
Prop == <>(x = 1)
DropC == <<x, z>>
DropW == <<x, c, z>>
====
