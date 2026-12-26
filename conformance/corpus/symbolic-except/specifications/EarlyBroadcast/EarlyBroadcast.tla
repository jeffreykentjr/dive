---- MODULE EarlyBroadcast ----
VARIABLE c
Init == c \in [alive : {TRUE}, sent : [{"p"} -> {"wait"}], decision : {"unknown"}]
Next == /\ c.alive
        /\ c.sent["p"] = "wait"
        /\ c' = [c EXCEPT !.sent = [@ EXCEPT !["p"] = c.decision]]
TypeInv == c \in [alive : BOOLEAN, sent : [{"p"} -> {"wait", "yes"}], decision : {"unknown", "yes"}]
====
