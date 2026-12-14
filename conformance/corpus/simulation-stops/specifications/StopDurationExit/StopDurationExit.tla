---- MODULE StopDurationExit ----
\* SmokeEWD998's StopAfter: TLCGet("duration") only in the condition of
\* TLCSet("exit", ...), where it can only choose when the run stops. Neither
\* stop is reached in five short traces.
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' = 1 - x
StopAfter ==
    TLCGet("config").mode = "simulate" =>
    \/ TLCSet("exit", TLCGet("duration") > 1000)
    \/ TLCSet("exit", TLCGet("diameter") > 100)
====
