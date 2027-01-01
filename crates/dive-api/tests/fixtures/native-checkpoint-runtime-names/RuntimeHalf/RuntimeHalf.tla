---- MODULE RuntimeHalf ----
EXTENDS Naturals,TLC,Sequences
VARIABLE n,s
Init == n=0 /\ s="zero"
Next == n<4 /\ n'=n+1 /\ s'=Tail("😀" \o ToString(n+1))
Inv == n<3
View == <<n,s>>
====
