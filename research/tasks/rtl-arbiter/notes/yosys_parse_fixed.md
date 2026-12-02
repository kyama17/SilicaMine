# Post-merge note: the arbiter RTL now parses in Yosys 0.33

The G0 recorded that `rtl/rr_arbiter.sv` could not be read by the pinned Yosys
0.33 (`int'(ptr_q)` at line 29).  That was fixed afterwards, outside the task
contract:

```diff
-      idx = (int'(ptr_q) + m) % N_REQ;
+      idx = (ptr_q + m) % N_REQ;   // ptr_q is PTR_W bits; the sum is widened
```

- `read_verilog -sv rtl/rr_arbiter.sv` now exits 0 (checked with
  `scripts/check_rtl_yosys.py`).
- Icarus co-simulation is unchanged: `python3 scripts/rtl_cosim.py` reports
  6/6 cases PASS (the arbiter case included).
- The generated route **remains out of scope**: the elaborated netlist has 73
  cells, 28 outside the emitter's accepted set (`$mod` 4, `$shiftx` 4, `$shift`
  7, `$neg` 7, `$or` 3, `$logic_and` 3), so the emitter refuses it rather than
  emit a model it cannot justify.

The frozen contract, the headline and the four corollaries are unaffected.
