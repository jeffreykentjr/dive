---- MODULE Clock ----
\* A clock and a timer in one next-state relation: each part may stutter.
EXTENDS Integers
VARIABLES hour, now, timer
Tick == hour' = (hour + 1) % 3
Advance == now' \in {r \in 0..4 : r > now} /\ UNCHANGED hour
Timer == timer' = IF Tick THEN 0 ELSE timer + (now' - now)
Init == hour \in 0..2 /\ now = 0 /\ timer = 0
Next == /\ [Advance]_now
        /\ [Tick]_hour
        /\ Timer
        /\ Tick => timer >= 1
        /\ timer' <= 3
Spec == Init /\ [][Next]_<<hour, now, timer>>
Bounded == timer <= 3 /\ timer <= now
====
