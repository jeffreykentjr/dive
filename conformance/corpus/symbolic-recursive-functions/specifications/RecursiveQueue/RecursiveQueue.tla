---- MODULE RecursiveQueue ----
EXTENDS Integers, Sequences
(* The memory after the writes that wait in a queue: a function returned by a
   recursion whose domain grows with the queue. *)
CONSTANTS Client, Adr, Val
VARIABLES mem, queue
Request == [op : {"Rd"}, adr : Adr] \cup [op : {"Wr"}, adr : Adr, val : Val]
view == LET f[i \in 0..Len(queue)] ==
              IF i = 0 THEN mem
              ELSE IF queue[i][2].op = "Rd" THEN f[i - 1]
              ELSE [f[i - 1] EXCEPT ![queue[i][2].adr] = queue[i][2].val]
        IN  f[Len(queue)]
TypeOK == mem \in [Adr -> Val] /\ queue \in Seq(Client \X Request)
Init == mem \in [Adr -> Val] /\ queue = << >>
Put == \E p \in Client, r \in Request :
         /\ Len(queue) < 2
         /\ queue' = Append(queue, <<p, r>>)
         /\ mem' = mem
         /\ r.op = "Wr" => view'[r.adr] = r.val
Take == /\ queue # << >>
        /\ queue' = Tail(queue)
        /\ mem' = IF Head(queue)[2].op = "Rd" THEN mem
                  ELSE [mem EXCEPT ![Head(queue)[2].adr] = Head(queue)[2].val]
        /\ view' = view
Next == Put \/ Take
Inv == view \in [Adr -> Val] /\ (queue = << >> => view = mem)
====
