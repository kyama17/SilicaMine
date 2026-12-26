// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// SilicaMine Yosys 0.71 compatibility shim for the pinned commit
// d1ab82dcb108f7d3d1cc9742eee3ab4858a4457e.  The upstream enum typedef
// `typedef enum action_mask_t {Clr=4'h1, Set=4'h2, Incr=4'h4, Decr=4'h8} action_e;`
// is represented as 4-bit localparams; values and widths are unchanged.
package prim_count_pkg;
  typedef logic [3:0] action_mask_t;
  localparam logic [3:0] Clr  = 4'h1;
  localparam logic [3:0] Set  = 4'h2;
  localparam logic [3:0] Incr = 4'h4;
  localparam logic [3:0] Decr = 4'h8;
endpackage : prim_count_pkg
