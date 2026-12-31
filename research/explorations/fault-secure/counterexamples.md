# Counterexample replays

## flip wptrPri[0] value=None (trace `directed_fill_full_drain`, inject cycle 0)

- detected=True, first_cycle=0, first_signals=['depth', 'rvalid'], replay_matches_example=True, err_invariant_violated=True

| cyc | in (wv,wd,rr) | golden state (wpri,wsec,rpri,rsec,werr,rerr,under,storage) | golden out (wready,rvalid,rdata,full,depth,err) | faulty state | faulty out | mismatch | inv_ok |
|---|---|---|---|---|---|---|---|
| 0 | (1,10,0) | `0011/0011000/0000000000000000` | `1,0,00,0,0,0` | `0111/0011000/0000000000000000` | `1,1,00,0,1,0` | depth,rvalid | False |
| 1 | (1,11,0) | `0110/0011000/0000000000010001` | `1,1,11,0,1,0` | `1001/0011100/0001000100000000` | `0,1,00,1,2,1` | depth,err,full,rdata,wready | False |
| 2 | (1,12,0) | `1001/0011000/0001001000010001` | `0,1,11,1,2,0` | `1001/0011000/0001000100000000` | `0,1,00,1,2,0` | rdata | True |

## flip wptrSec[0] value=None (trace `directed_fill_full_drain`, inject cycle 0)

- detected=True, first_cycle=1, first_signals=['err'], replay_matches_example=True, err_invariant_violated=True

| cyc | in (wv,wd,rr) | golden state (wpri,wsec,rpri,rsec,werr,rerr,under,storage) | golden out (wready,rvalid,rdata,full,depth,err) | faulty state | faulty out | mismatch | inv_ok |
|---|---|---|---|---|---|---|---|
| 0 | (1,10,0) | `0011/0011000/0000000000000000` | `1,0,00,0,0,0` | `0010/0011000/0000000000000000` | `1,0,00,0,0,0` |  | False |
| 1 | (1,11,0) | `0110/0011000/0000000000010001` | `1,1,11,0,1,0` | `0101/0011100/0000000000010001` | `1,1,11,0,1,1` | err | False |
| 2 | (1,12,0) | `1001/0011000/0001001000010001` | `0,1,11,1,2,0` | `1001/0011100/0001001000010001` | `0,1,11,1,2,1` | err | False |
| 3 | (1,13,0) | `1001/0011000/0001001000010001` | `0,1,11,1,2,0` | `1001/0011000/0001001000010001` | `0,1,11,1,2,0` |  | True |

## flip storage[5] value=None (trace `directed_fill_full_drain`, inject cycle 0)

- detected=False, first_cycle=None, first_signals=None, replay_matches_example=True, err_invariant_violated=False

| cyc | in (wv,wd,rr) | golden state (wpri,wsec,rpri,rsec,werr,rerr,under,storage) | golden out (wready,rvalid,rdata,full,depth,err) | faulty state | faulty out | mismatch | inv_ok |
|---|---|---|---|---|---|---|---|
| 0 | (1,10,0) | `0011/0011000/0000000000000000` | `1,0,00,0,0,0` | `0011/0011000/0000000000100000` | `1,0,00,0,0,0` |  | True |
| 1 | (1,11,0) | `0110/0011000/0000000000010001` | `1,1,11,0,1,0` | `0110/0011000/0000000000010001` | `1,1,11,0,1,0` |  | True |
| 2 | (1,12,0) | `1001/0011000/0001001000010001` | `0,1,11,1,2,0` | `1001/0011000/0001001000010001` | `0,1,11,1,2,0` |  | True |
| 3 | (1,13,0) | `1001/0011000/0001001000010001` | `0,1,11,1,2,0` | `1001/0011000/0001001000010001` | `0,1,11,1,2,0` |  | True |
| 4 | (1,20,0) | `1001/0011000/0001001000010001` | `0,1,11,1,2,0` | `1001/0011000/0001001000010001` | `0,1,11,1,2,0` |  | True |
| 5 | (1,21,0) | `1001/0011000/0001001000010001` | `0,1,11,1,2,0` | `1001/0011000/0001001000010001` | `0,1,11,1,2,0` |  | True |
| … | | | | | | | |
| 20 | (1,36,1) | `0110/0011000/0011010100110110` | `1,1,36,0,1,0` | `0110/0011000/0011010100110110` | `1,1,36,0,1,0` |  | True |
| 21 | (1,37,1) | `1001/0110000/0011011100110110` | `1,1,37,0,1,0` | `1001/0110000/0011011100110110` | `1,1,37,0,1,0` |  | True |
| 22 | (1,10,0) | `1100/0110000/0011011100010000` | `0,1,37,1,2,0` | `1100/0110000/0011011100010000` | `0,1,37,1,2,0` |  | True |
| 23 | (1,11,0) | `1100/0110000/0011011100010000` | `0,1,37,1,2,0` | `1100/0110000/0011011100010000` | `0,1,37,1,2,0` |  | True |

## stuck0 wErr[0] value=0 (trace `directed_fill_full_drain`, inject cycle 0)

- detected=False, first_cycle=None, first_signals=None, replay_matches_example=True, err_invariant_violated=False

| cyc | in (wv,wd,rr) | golden state (wpri,wsec,rpri,rsec,werr,rerr,under,storage) | golden out (wready,rvalid,rdata,full,depth,err) | faulty state | faulty out | mismatch | inv_ok |
|---|---|---|---|---|---|---|---|
| 0 | (1,10,0) | `0011/0011000/0000000000000000` | `1,0,00,0,0,0` | `0011/0011000/0000000000000000` | `1,0,00,0,0,0` |  | True |
| 1 | (1,11,0) | `0110/0011000/0000000000010001` | `1,1,11,0,1,0` | `0110/0011000/0000000000010001` | `1,1,11,0,1,0` |  | True |
| 2 | (1,12,0) | `1001/0011000/0001001000010001` | `0,1,11,1,2,0` | `1001/0011000/0001001000010001` | `0,1,11,1,2,0` |  | True |
| 3 | (1,13,0) | `1001/0011000/0001001000010001` | `0,1,11,1,2,0` | `1001/0011000/0001001000010001` | `0,1,11,1,2,0` |  | True |
| 4 | (1,20,0) | `1001/0011000/0001001000010001` | `0,1,11,1,2,0` | `1001/0011000/0001001000010001` | `0,1,11,1,2,0` |  | True |
| 5 | (1,21,0) | `1001/0011000/0001001000010001` | `0,1,11,1,2,0` | `1001/0011000/0001001000010001` | `0,1,11,1,2,0` |  | True |
| … | | | | | | | |
| 20 | (1,36,1) | `0110/0011000/0011010100110110` | `1,1,36,0,1,0` | `0110/0011000/0011010100110110` | `1,1,36,0,1,0` |  | True |
| 21 | (1,37,1) | `1001/0110000/0011011100110110` | `1,1,37,0,1,0` | `1001/0110000/0011011100110110` | `1,1,37,0,1,0` |  | True |
| 22 | (1,10,0) | `1100/0110000/0011011100010000` | `0,1,37,1,2,0` | `1100/0110000/0011011100010000` | `0,1,37,1,2,0` |  | True |
| 23 | (1,11,0) | `1100/0110000/0011011100010000` | `0,1,37,1,2,0` | `1100/0110000/0011011100010000` | `0,1,37,1,2,0` |  | True |

## stuck1 underRst[0] value=1 (trace `directed_fill_full_drain`, inject cycle 0)

- detected=True, first_cycle=0, first_signals=['wready'], replay_matches_example=True, err_invariant_violated=False

| cyc | in (wv,wd,rr) | golden state (wpri,wsec,rpri,rsec,werr,rerr,under,storage) | golden out (wready,rvalid,rdata,full,depth,err) | faulty state | faulty out | mismatch | inv_ok |
|---|---|---|---|---|---|---|---|
| 0 | (1,10,0) | `0011/0011000/0000000000000000` | `1,0,00,0,0,0` | `0011/0011001/0000000000000000` | `0,0,00,0,0,0` | wready | True |
| 1 | (1,11,0) | `0110/0011000/0000000000010001` | `1,1,11,0,1,0` | `0011/0011001/0000000000000000` | `0,0,00,0,0,0` | depth,rdata,rvalid,wready | True |
| 2 | (1,12,0) | `1001/0011000/0001001000010001` | `0,1,11,1,2,0` | `0011/0011001/0000000000000000` | `0,0,00,0,0,0` | depth,full,rdata,rvalid | True |

## arst_bitflip wptrPri[0] value=1 (trace `directed_fill_full_drain`, inject cycle -1)

- detected=True, first_cycle=-1, first_signals=['depth', 'rvalid'], replay_matches_example=True, err_invariant_violated=True

| cyc | in (wv,wd,rr) | golden state (wpri,wsec,rpri,rsec,werr,rerr,under,storage) | golden out (wready,rvalid,rdata,full,depth,err) | faulty state | faulty out | mismatch | inv_ok |
|---|---|---|---|---|---|---|---|
| 0 | (1,10,0) | `0011/0011000/0000000000000000` | `1,0,00,0,0,0` | `0111/0011100/0000000000000000` | `1,1,00,0,1,1` | depth,err,rvalid | False |
| 1 | (1,11,0) | `0110/0011000/0000000000010001` | `1,1,11,0,1,0` | `1001/0011100/0001000100000000` | `0,1,00,1,2,1` | depth,err,full,rdata,wready | False |

## spurious_reset rst_ni[0] value=0 (trace `directed_fill_full_drain`, inject cycle 0)

- detected=True, first_cycle=0, first_signals=['wready'], replay_matches_example=True, err_invariant_violated=False

| cyc | in (wv,wd,rr) | golden state (wpri,wsec,rpri,rsec,werr,rerr,under,storage) | golden out (wready,rvalid,rdata,full,depth,err) | faulty state | faulty out | mismatch | inv_ok |
|---|---|---|---|---|---|---|---|
| 0 | (1,10,0) | `0011/0011000/0000000000000000` | `1,0,00,0,0,0` | `0011/0011001/0000000000000000` | `0,0,00,0,0,0` | wready | True |
| 1 | (1,11,0) | `0110/0011000/0000000000010001` | `1,1,11,0,1,0` | `0011/0011000/0000000000000000` | `1,0,00,0,0,0` | depth,rdata,rvalid | True |
| 2 | (1,12,0) | `1001/0011000/0001001000010001` | `0,1,11,1,2,0` | `0110/0011000/0000000000010010` | `1,1,12,0,1,0` | depth,full,rdata,wready | True |
