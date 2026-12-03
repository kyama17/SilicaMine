# Candidate theorem

Name: `primFifo_depth_o_eq_count`

Statement: `gDepth s = (toRtl s).count`

Distinguishing trace: `w=0,r=3,under=0,storage=0x0000,rst=1,wvalid=0,rready=0,wdata=0x00`

Propose alternative abstract-protocol theorems that hold for the original netlist and fail on the mutant. Use only port names and abstract state; never hard-code a cycle number or an internal net name. Every proposal is checked by the Lean kernel.
