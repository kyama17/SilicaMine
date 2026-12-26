import SilicaMine

-- Core / Arithmetic
#print axioms SilicaMine.Arithmetic.halfAdder_spec
#print axioms SilicaMine.Arithmetic.fullAdder_spec
#print axioms SilicaMine.Arithmetic.fullAdder_eq_fromHA
#print axioms SilicaMine.Arithmetic.rca_toNat
#print axioms SilicaMine.Arithmetic.rca_eq_add
#print axioms SilicaMine.Arithmetic.rca_cout_iff
#print axioms SilicaMine.Arithmetic.rca_comm
#print axioms SilicaMine.Arithmetic.prefixOp_assoc
#print axioms SilicaMine.Arithmetic.prefixAdder_eq_rca
#print axioms SilicaMine.Arithmetic.prefixAdder_toNat
#print axioms SilicaMine.Arithmetic.prefixAdder_eq_add
#print axioms SilicaMine.Arithmetic.prefixAdder_cout_iff
#print axioms SilicaMine.Arithmetic.mul_toNat
#print axioms SilicaMine.Arithmetic.mul_eq_mul
#print axioms SilicaMine.Arithmetic.mul_comm
#print axioms SilicaMine.Arithmetic.mul_zero
#print axioms SilicaMine.Arithmetic.mul_one
#print axioms SilicaMine.Arithmetic.exactMul_eq_mul
#print axioms SilicaMine.Arithmetic.truncMul_approxRefines_mul

-- Latency-indexed approximate refinement
#print axioms SilicaMine.Core.latencyRefines_weaken
#print axioms SilicaMine.Core.latencyRefines_register
#print axioms SilicaMine.Core.latencyRefines_seq
#print axioms SilicaMine.Core.pipeApprox_latency

-- Skid buffer
#print axioms SilicaMine.Protocol.skid_inv_holds
#print axioms SilicaMine.Protocol.skid_reset_safe
#print axioms SilicaMine.Protocol.skid_output_stable
#print axioms SilicaMine.Protocol.skid_data_integrity
#print axioms SilicaMine.Protocol.skid_bounded_occupancy
#print axioms SilicaMine.Protocol.skid_zero_bubble_streaming

-- Sync FIFO
#print axioms SilicaMine.Protocol.fifo_inv_holds
#print axioms SilicaMine.Protocol.fifo_reset_safe
#print axioms SilicaMine.Protocol.fifo_output_stable
#print axioms SilicaMine.Protocol.fifo_data_integrity
#print axioms SilicaMine.Protocol.fifo_bounded_occupancy

-- RTL link: sync_fifo
#print axioms SilicaMine.Spec.rtlFifo_one_step
#print axioms SilicaMine.Spec.rtlFifo_trace
#print axioms SilicaMine.Spec.rtlFifo_out_eq
#print axioms SilicaMine.Spec.rtlFifo_inv_step
#print axioms SilicaMine.Spec.rtlFifo_inv_holds
#print axioms SilicaMine.Spec.rtlFifo_reset_safe
#print axioms SilicaMine.Spec.rtlFifo_output_stable
#print axioms SilicaMine.Spec.rtlFifoStep_output_stable
#print axioms SilicaMine.Spec.rtlFifo_step_queue_eq
#print axioms SilicaMine.Spec.rtlFifo_data_integrity
#print axioms SilicaMine.Spec.rtlFifo_bounded_occupancy
#print axioms SilicaMine.Spec.rtlFifo_outValid_iff
#print axioms SilicaMine.Spec.rtlFifo_ptrW_spec
#print axioms SilicaMine.Spec.rtlFifo_countW_spec

-- Round-robin arbiter
#print axioms SilicaMine.Protocol.arbiter_onehot0
#print axioms SilicaMine.Protocol.arbiter_grant_implies_req
#print axioms SilicaMine.Protocol.arbiter_work_conserving
#print axioms SilicaMine.Protocol.arbiter_starvation_free

-- RTL link: rr_arbiter at N_REQ = 4 (issue #38)
#print axioms SilicaMine.Spec.rtlArbiterAbs_init
#print axioms SilicaMine.Spec.rtlArbiter_one_step
#print axioms SilicaMine.Spec.rtlArbiter_trace
#print axioms SilicaMine.Spec.rtlArbiter_out_eq
#print axioms SilicaMine.Spec.rtlArbiter_output
#print axioms SilicaMine.Spec.rtlArbiterInv_init
#print axioms SilicaMine.Spec.rtlArbiterInv_step
#print axioms SilicaMine.Spec.rtlArbiterInv_holds
#print axioms SilicaMine.Spec.rtlArbiterInv_iff_grantShape
#print axioms SilicaMine.Spec.rtlArbiter_inv
#print axioms SilicaMine.Spec.rtlArbiter_onehot0
#print axioms SilicaMine.Spec.rtlArbiter_grant_implies_req
#print axioms SilicaMine.Spec.rtlArbiter_work_conserving
#print axioms SilicaMine.Spec.rtlArbiter_starvation_free

-- Generated rr_arbiter link at N_REQ = 4 (issue #42)
#print axioms SilicaMine.Spec.shiftx_in_range
#print axioms SilicaMine.Spec.reqWord_getLsbD
#print axioms SilicaMine.Spec.rtlArbiterStep_req_congr
#print axioms SilicaMine.Spec.gStep_state
#print axioms SilicaMine.Spec.genArb_step
#print axioms SilicaMine.Spec.genArb_reset
#print axioms SilicaMine.Spec.genArb_init
#print axioms SilicaMine.Spec.genArb_out
#print axioms SilicaMine.Spec.genArb_trace
#print axioms SilicaMine.Spec.genArb_onehot0
#print axioms SilicaMine.Spec.genArb_grant_implies_req
#print axioms SilicaMine.Spec.genArb_work_conserving
#print axioms SilicaMine.Spec.genArb_starvation_free

-- AXI4-Lite slave
#print axioms SilicaMine.Protocol.axi_slave_inv_holds
#print axioms SilicaMine.Protocol.axi_slave_reset_safe
#print axioms SilicaMine.Protocol.axi_slave_b_stable
#print axioms SilicaMine.Protocol.axi_slave_r_stable
#print axioms SilicaMine.Protocol.axi_slave_no_spurious_b
#print axioms SilicaMine.Protocol.axi_slave_no_spurious_r
#print axioms SilicaMine.Protocol.axi_slave_b_liveness
#print axioms SilicaMine.Protocol.axi_slave_r_liveness
#print axioms SilicaMine.Protocol.axi_slave_write_then_read

-- Approximate arithmetic / quantization
#print axioms SilicaMine.Approx.uniform_quant_error_bound
#print axioms SilicaMine.Approx.int4_quant_error_bound
#print axioms SilicaMine.Approx.int8_quant_error_bound
#print axioms SilicaMine.Approx.quant_dot_product_error_bound
#print axioms SilicaMine.Approx.fp8_neg_real
#print axioms SilicaMine.Approx.fp8_e4m3_round_error_bound

-- The E4M3 surrogate--FloatLib bridge (fp8-nan-bridge, issue #36)
#print axioms SilicaMine.Approx.fp8ToReal_eq_toReal_of_nonNan
#print axioms SilicaMine.Approx.abs_fp8ToReal_le_448
#print axioms SilicaMine.Approx.abs_fp8ToReal_le_448_sharp
#print axioms SilicaMine.Approx.fp8IsNaN_iff
#print axioms SilicaMine.Approx.fp8IsNaN_eq_model_isNaN
#print axioms SilicaMine.Approx.bridge_fails_on_nanCode
#print axioms SilicaMine.Approx.approxMul_toNat
#print axioms SilicaMine.Approx.approxMul_error_bound

-- MX E8M0 block-scale policy
#print axioms SilicaMine.Approx.ceilScale_step_lt_two
#print axioms SilicaMine.Approx.scale_policy_separation
#print axioms SilicaMine.Approx.ceilScale_dot_budget_lt_two

-- MX E8M0 step-versus-error gap
#print axioms SilicaMine.Approx.error_ratio_unbounded
#print axioms SilicaMine.Approx.error_ratio_exceeds_two

-- 2:4 structured-sparsity mask optimality (unit-metric squared error)
#print axioms SilicaMine.Approx.top2_mask_optimal
#print axioms SilicaMine.Approx.top2_attained
#print axioms SilicaMine.Approx.top2_kept_le
#print axioms SilicaMine.Approx.exchange_strict
#print axioms SilicaMine.Approx.top2_mask_optimal_iff
#print axioms SilicaMine.Approx.top2_error_le_two_thirdsq
#print axioms SilicaMine.Approx.argmin_not_unique
#print axioms SilicaMine.Approx.roundToInt_asym
#print axioms SilicaMine.Approx.tiebreak_matters

-- MXFP8 block-scale error theory
#print axioms SilicaMine.Approx.e8m0ToReal_pos
#print axioms SilicaMine.Approx.e8m0ToReal_mul
#print axioms SilicaMine.Approx.mxBlockDot_eq_factored
#print axioms SilicaMine.Approx.mx_block_quant_error_bound
#print axioms SilicaMine.Approx.mx_block_dot_error_bound
#print axioms SilicaMine.Approx.mx_multi_block_dot_error_bound
#print axioms SilicaMine.Approx.mx_outlier_scale_coupling

-- Approximate systolic array
#print axioms SilicaMine.Approx.pe_approx_step_error
#print axioms SilicaMine.Approx.systolic_stall_invariance
#print axioms SilicaMine.Approx.systolic_chain_error_bound
#print axioms SilicaMine.Approx.systolic_array_error_tight

-- Compositional approximate refinement
#print axioms SilicaMine.Core.approxRefines_trans
#print axioms SilicaMine.Core.approxRefines_par_max
#print axioms SilicaMine.Core.approxRefines_par_add
#print axioms SilicaMine.Core.approxRefines_seq_lipschitz
#print axioms SilicaMine.Core.approxRefines_accum_linear
#print axioms SilicaMine.Core.approxRefines_feedback_contraction
#print axioms SilicaMine.Core.truncMul_approxRefines

-- Unified MXFP8 systolic array via ApproxRefines
#print axioms SilicaMine.Approx.mxfp8_beat_dot_error
#print axioms SilicaMine.Approx.mxfp8_systolic_stall_invariance
#print axioms SilicaMine.Approx.mxfp8_systolic_step_error
#print axioms SilicaMine.Approx.mxfp8_systolic_accum_error
#print axioms SilicaMine.Approx.mxfp8_systolic_stage_approxRefines
#print axioms SilicaMine.Approx.mxfp8_systolic_leaky_approxRefines
#print axioms SilicaMine.Approx.mxfp8_systolic_outlier_impact

-- Hybrid bv_decide fixed-width bridge
#print axioms SilicaMine.Spec.rca_bv_decide_16
#print axioms SilicaMine.Spec.prefixAdder_bv_decide_16
#print axioms SilicaMine.Spec.rca_at_16_via_induction
#print axioms SilicaMine.Spec.prefixAdder_eq_rca_at_16_via_induction

-- Saturating accumulator & stochastic rounding
#print axioms SilicaMine.Approx.satClamp_lipschitz
#print axioms SilicaMine.Approx.satClamp_overflow_penalty
#print axioms SilicaMine.Approx.satAcc_stall_invariance
#print axioms SilicaMine.Approx.satAcc_no_overflow
#print axioms SilicaMine.Approx.satAcc_error_bound
#print axioms SilicaMine.Approx.satAcc_error_tight
#print axioms SilicaMine.Approx.stochastic_round_unbiased
#print axioms SilicaMine.Approx.stochastic_round_variance_bound
#print axioms SilicaMine.Approx.stochastic_round_sum_unbiased

-- W-bit truncated divider (issue #3)
#print axioms SilicaMine.Approx.width_div_error_eq
#print axioms SilicaMine.Approx.width_div_feasible
#print axioms SilicaMine.Approx.width_div_sharp
#print axioms SilicaMine.Approx.width_div_error_le_one
#print axioms SilicaMine.Approx.width_div_worst

-- Saturating reduction trees
#print axioms SilicaMine.Approx.SatTree.final_clamp_optimal
#print axioms SilicaMine.Approx.SatTree.distributed_strictly_worse
#print axioms SilicaMine.Approx.SatTree.penalty_tight_fullTree

-- Two-clock FIFO (CDC) with Gray-coded pointers
#print axioms SilicaMine.Protocol.gray_inj_on
#print axioms SilicaMine.Protocol.gray_step_oneBit
#print axioms SilicaMine.Protocol.grayDecode_sample
#print axioms SilicaMine.Protocol.sampled_pointer_conservative
#print axioms SilicaMine.Protocol.time_split
#print axioms SilicaMine.Protocol.no_overflow
#print axioms SilicaMine.Protocol.no_underflow
#print axioms SilicaMine.Protocol.pops_prefix
#print axioms SilicaMine.Protocol.kth_pop

-- Bounded-gap end-to-end latency of the two-clock FIFO
#print axioms SilicaMine.Protocol.service_within_window
#print axioms SilicaMine.Protocol.first_pop_within
#print axioms SilicaMine.Protocol.pops_advance_while_pending
#print axioms SilicaMine.Protocol.cdc_delay_bound
#print axioms SilicaMine.Protocol.cdc_delay_P2
#print axioms SilicaMine.Protocol.cdc_delay_unbounded
#print axioms SilicaMine.Protocol.cdc_depth_sizing
#print axioms SilicaMine.Protocol.cdc_delay_attained_d1_p2
#print axioms SilicaMine.Protocol.cdc_delay_attained_d2_p3
#print axioms SilicaMine.Protocol.blockSched_gap
#print axioms SilicaMine.Protocol.delay_eq_natFind
#print axioms SilicaMine.Protocol.no_sync_stage

-- Deadline-indexed anytime refinement
#print axioms SilicaMine.Approx.iterate_error
#print axioms SilicaMine.Approx.residual_error
#print axioms SilicaMine.Approx.runResidual_error
#print axioms SilicaMine.Approx.earlyExit_deadline
#print axioms SilicaMine.Approx.deadlineRefines_seq
#print axioms SilicaMine.Approx.affine_contraction
#print axioms SilicaMine.Approx.affine_fixedPoint

-- RTL link pilot (skid buffer)
#print axioms SilicaMine.Spec.rtlSkid_one_step
#print axioms SilicaMine.Spec.rtlSkid_trace
#print axioms SilicaMine.Spec.rtlSkid_inv
#print axioms SilicaMine.Spec.rtlSkid_output
#print axioms SilicaMine.Spec.skid_latency_one
#print axioms SilicaMine.Spec.rtlSkid_latency_one
#print axioms SilicaMine.Spec.rtlSkid_output_stable
#print axioms SilicaMine.Spec.rtlSkid_data_integrity
#print axioms SilicaMine.Spec.rtlSkid_bounded_occupancy

-- Yosys JSON -> Lean Rtl translation validation (DATA_W = 1)
#print axioms SilicaMine.Spec.yosysSkid_trace
#print axioms SilicaMine.Spec.yosysSkid_step
#print axioms SilicaMine.Spec.yosysSkid_reset
#print axioms SilicaMine.Spec.yosysSkid_init
#print axioms SilicaMine.Spec.yosysSkid_out
#print axioms SilicaMine.Spec.yosysSkid_run
#print axioms SilicaMine.Spec.yosysSkid_one_step
#print axioms SilicaMine.Spec.yosysSkid_inv
#print axioms SilicaMine.Spec.yosysSkid_output
#print axioms SilicaMine.Spec.yosysSkid_inStepList_eq
#print axioms SilicaMine.Spec.yosysSkid_outStepList_eq
#print axioms SilicaMine.Spec.yosysSkid_output_stable
#print axioms SilicaMine.Spec.yosysSkid_data_integrity
#print axioms SilicaMine.Spec.yosysSkid_bounded_occupancy

-- Yosys JSON -> Lean Rtl translation validation at a symbolic DATA_W
#print axioms SilicaMine.Spec.yosysSkidParam_step
#print axioms SilicaMine.Spec.yosysSkidParam_reset
#print axioms SilicaMine.Spec.yosysSkidParam_init
#print axioms SilicaMine.Spec.yosysSkidParam_out
#print axioms SilicaMine.Spec.yosysSkidParam_run
#print axioms SilicaMine.Spec.yosysSkidParam_trace
#print axioms SilicaMine.Spec.yosysSkidParam_one_step
#print axioms SilicaMine.Spec.yosysSkidParam_output
#print axioms SilicaMine.Spec.yosysSkidParam_inv
#print axioms SilicaMine.Spec.yosysSkidParam_output_stable
#print axioms SilicaMine.Spec.yosysSkidParam_data_integrity
#print axioms SilicaMine.Spec.yosysSkidParam_bounded_occupancy

-- ONFI 6.0 timing contract
#print axioms SilicaMine.Spec.pollWait_ge
#print axioms SilicaMine.Spec.pollWait_lt
#print axioms SilicaMine.Spec.pollWait_least
#print axioms SilicaMine.Spec.read_poll_wcet
#print axioms SilicaMine.Spec.read_timer_wcet
#print axioms SilicaMine.Spec.program_poll_wcet
#print axioms SilicaMine.Spec.erase_poll_wcet
#print axioms SilicaMine.Spec.program_retry_wcet
#print axioms SilicaMine.Spec.readBound_mono_tR

-- Deadline-indexed stochastic-rounding contract
#print axioms SilicaMine.Approx.sr_deadline_mean_tail
#print axioms SilicaMine.Approx.sr_deadline_latency
#print axioms SilicaMine.Approx.sr_deadline_contract
#print axioms SilicaMine.Approx.srRadius_antitone
#print axioms SilicaMine.Approx.sr_deadline_epsilon
#print axioms SilicaMine.Approx.sr_deadline_of_tail

-- Deadline-indexed 2:4-vs-dense policy crossover (task deadline-policy)
#print axioms SilicaMine.Approx.policy_crossover_iff
#print axioms SilicaMine.Approx.sparse_witness
#print axioms SilicaMine.Approx.dense_witness

-- TileLink-UL protocol & slave
#print axioms SilicaMine.Protocol.tlul_slave_inv_holds
#print axioms SilicaMine.Protocol.tlul_slave_reset_safe
#print axioms SilicaMine.Protocol.tlul_slave_d_stable
#print axioms SilicaMine.Protocol.tlul_slave_opcode_match
#print axioms SilicaMine.Protocol.tlul_slave_no_spurious_d
#print axioms SilicaMine.Protocol.tlul_slave_put_then_get
#print axioms SilicaMine.Protocol.tlul_slave_d_liveness

-- Softmax ℓ1 sensitivity (task softmax-l1)
#print axioms SilicaMine.Approx.softmax_l1_lipschitz
#print axioms SilicaMine.Approx.attention_weights_l1_le_mxfp8
#print axioms SilicaMine.Approx.softmax_l1_ratio_tendsto
#print axioms SilicaMine.Approx.softmax_l1_bound_is_sharp

-- Deadline-indexed cost refinement
#print axioms SilicaMine.Core.costRefines_mono
#print axioms SilicaMine.Core.costRefines_of_latencyRefines

-- AXI4-Lite write-transaction cost (RTL-corresponded slave)
#print axioms SilicaMine.Spec.axi_write_cost_eq
#print axioms SilicaMine.Spec.axi_write_wcet
#print axioms SilicaMine.Spec.axi_write_cost_two_attained
#print axioms SilicaMine.Spec.axi_write_costRefines
#print axioms SilicaMine.Spec.axi_write_no_const_latency

-- Four-state -> two-state refinement (issue #14)
#print axioms SilicaMine.Spec.alpha_eval4
#print axioms SilicaMine.Spec.rtlSkidAbs4_init
#print axioms SilicaMine.Spec.rtlSkid_xfree_step
#print axioms SilicaMine.Spec.rtlSkid_xfree_trace
#print axioms SilicaMine.Spec.rtlSkid_xfree_necessary

-- Syntactic X-optimism checker (issue #40)
#print axioms SilicaMine.Spec.absE_sound
#print axioms SilicaMine.Spec.taint_sound
#print axioms SilicaMine.Spec.taint_conservative
#print axioms SilicaMine.Spec.classification_counts
#print axioms SilicaMine.Spec.Expr.eq_iff
#print axioms SilicaMine.Spec.muxA_sound

-- Stateful X-taint detector (issue #53)
#print axioms SilicaMine.Spec.xHold_step
#print axioms SilicaMine.Spec.xRun_hold
#print axioms SilicaMine.Spec.xRst_x_optimism
#print axioms SilicaMine.Spec.xDet_sound
#print axioms SilicaMine.Spec.xMux_sound
#print axioms SilicaMine.Spec.xMux_false_positive

-- Generated sync_fifo at DEPTH = 2, symbolic DATA_W (yosys-fifo-param, F3a)
#print axioms SilicaMine.Spec.yosysFifoParam_step
#print axioms SilicaMine.Spec.yosysFifoParam_reset
#print axioms SilicaMine.Spec.yosysFifoParam_init
#print axioms SilicaMine.Spec.yosysFifoParam_out
#print axioms SilicaMine.Spec.yosysFifoParam_run
#print axioms SilicaMine.Spec.yosysFifoParam_trace
#print axioms SilicaMine.Spec.yosysFifoParam_one_step
#print axioms SilicaMine.Spec.yosysFifoParam_inv
#print axioms SilicaMine.Spec.yosysFifoParam_output
#print axioms SilicaMine.Spec.yosysFifoParam_inStep_eq
#print axioms SilicaMine.Spec.yosysFifoParam_outStep_eq
#print axioms SilicaMine.Spec.yosysFifoParam_step_queue_eq
#print axioms SilicaMine.Spec.yosysFifoParam_output_stable
#print axioms SilicaMine.Spec.yosysFifoParam_data_integrity
#print axioms SilicaMine.Spec.yosysFifoParam_bounded_occupancy

-- Sampled-DEPTH translation validation and the 2^k schema boundary (fifo-depth-harness, F3b)
#print axioms SilicaMine.Spec.fifoSchema_step_pow2
#print axioms SilicaMine.Spec.fifoSchema_step_fails_d3
#print axioms SilicaMine.Spec.fifoD2_step
#print axioms SilicaMine.Spec.fifoD3_step
#print axioms SilicaMine.Spec.fifoD4_step
#print axioms SilicaMine.Spec.fifoD2_init
#print axioms SilicaMine.Spec.fifoD3_init
#print axioms SilicaMine.Spec.fifoD4_init
#print axioms SilicaMine.Spec.fifoD2_reset
#print axioms SilicaMine.Spec.fifoD3_reset
#print axioms SilicaMine.Spec.fifoD4_reset
#print axioms SilicaMine.Spec.fifoD2_out
#print axioms SilicaMine.Spec.fifoD3_out
#print axioms SilicaMine.Spec.fifoD4_out

-- External OpenTitan prim_fifo_sync link at Depth = 2, Width = 8 (opentitan-fifo, issue #46)
#print axioms SilicaMine.Spec.primFifo_one_step
#print axioms SilicaMine.Spec.primFifo_abs_step
#print axioms SilicaMine.Spec.primFifo_reset
#print axioms SilicaMine.Spec.primFifo_init
#print axioms SilicaMine.Spec.primFifo_out
#print axioms SilicaMine.Spec.primFifo_run
#print axioms SilicaMine.Spec.primFifo_trace
#print axioms SilicaMine.Spec.primFifo_inv
#print axioms SilicaMine.Spec.primFifo_output
#print axioms SilicaMine.Spec.primFifo_step_queue_eq
#print axioms SilicaMine.Spec.primFifo_output_stable
#print axioms SilicaMine.Spec.primFifo_data_integrity
#print axioms SilicaMine.Spec.primFifo_bounded_occupancy

-- First stateful external-RTL link (prim-arbiter-curiosity, issue #50)
#print axioms SilicaMine.Spec.primArbiterPpc_first
#print axioms SilicaMine.Spec.primArbiterPpc_mask_top_step
#print axioms SilicaMine.Spec.primArbiterPpc_gnt_onehot0
#print axioms SilicaMine.Spec.primArbiterPpc_backpressure_lock
#print axioms SilicaMine.Spec.primArbiterPpc_idx_gnt_agree
#print axioms SilicaMine.Spec.primArbiterPpc_reset
#print axioms SilicaMine.Spec.primArbiterPpc_mask_wrap_killed

-- Larger-parameter prim_arbiter_ppc links + TCB-free MetaM reducer (issue #52)
#print axioms SilicaMine.Spec.maskTopInv4_iff_bv
#print axioms SilicaMine.Spec.maskTopInv8_iff_bv
#print axioms SilicaMine.Spec.onehot0_4_iff_bv
#print axioms SilicaMine.Spec.onehot0_8_iff_bv
#print axioms SilicaMine.Spec.primArbiterPpcData_eq
#print axioms SilicaMine.Spec.primArbiterPpcMaskTopStepEdp1
#print axioms SilicaMine.Spec.primArbiterPpcGntOnehot0Edp1
#print axioms SilicaMine.Spec.primArbiterPpcIdxGntAgreeEdp1
#print axioms SilicaMine.Spec.primArbiterPpcBackpressureLockEdp1
#print axioms SilicaMine.Spec.primArbiterPpcN8MaskTopStep
#print axioms SilicaMine.Spec.primArbiterPpcN8GntOnehot0
#print axioms SilicaMine.Spec.primArbiterPpcN8IdxGntAgree
#print axioms SilicaMine.Spec.primArbiterPpcN8BackpressureLock

-- Kernel-checked liveness / fairness derived from the pinned RTL (issue #56)
#print axioms SilicaMine.Spec.ppc_bounded_response4
#print axioms SilicaMine.Spec.ppc_rank_step4
#print axioms SilicaMine.Spec.ppc_bounded_response8
#print axioms SilicaMine.Spec.ppc_rank_step8
#print axioms SilicaMine.Spec.eventually_granted
#print axioms SilicaMine.Spec.no_starvation
#print axioms SilicaMine.Spec.ppc_liveness_transfer

-- Raw-port observables recovered by the curiosity loop (curiosity-blindspot, issue #48)
#print axioms SilicaMine.Spec.primFifo_full_o_iff_count_eq_two
#print axioms SilicaMine.Spec.primFifo_depth_o_eq_count
#print axioms SilicaMine.Spec.primFifo_full_o_iff_abstract_full

-- CDC safety of the adapted OpenTitan prim_fifo_async (issue #58)
#print axioms SilicaMine.Spec.primFifoAsync_bin2gray_roundtrip
#print axioms SilicaMine.Spec.primFifoAsync_gray_hamming_le_one
#print axioms SilicaMine.Spec.primFifoAsync_conversion_matches_protocol
#print axioms SilicaMine.Spec.primFifoAsync_resolve_holds_old_or_new
#print axioms SilicaMine.Spec.primFifoAsync_no_ghost_pointer
#print axioms SilicaMine.Spec.primFifoAsync_stale_invariant
#print axioms SilicaMine.Spec.primFifoAsync_full_conservative
#print axioms SilicaMine.Spec.primFifoAsync_empty_conservative
#print axioms SilicaMine.Spec.primFifoAsync_kth_pop

-- Generic forall-N prim_arbiter_ppc kernel API (issue #66)
#print axioms SilicaMine.Spec.PpcArbiterGeneric.ppcMaskTop_step
#print axioms SilicaMine.Spec.PpcArbiterGeneric.ppcRank_step
#print axioms SilicaMine.Spec.PpcArbiterGeneric.ppc_bounded_response
#print axioms SilicaMine.Spec.PpcArbiterGeneric.ppc_liveness_transfer
#print axioms SilicaMine.Spec.PpcArbiterGeneric.ppcStep_bridge4_mask
#print axioms SilicaMine.Spec.PpcArbiterGeneric.ppcMaskTop_step_bridge8
-- Width-generalised stateful X-taint detector (issue #67)
#print axioms SilicaMine.Spec.xHold_step_width
#print axioms SilicaMine.Spec.xSticky_until_clear_width
#print axioms SilicaMine.Spec.xRst_x_optimism_width
#print axioms SilicaMine.Spec.xMux_sound_width
#print axioms SilicaMine.Spec.xMux_false_positive_width
#print axioms SilicaMine.Spec.xTaintCountW_le_width
#print axioms SilicaMine.Spec.rtlSkid_xfree_trace_width
-- Cell-level X-shadow of the pinned Yosys netlist images (issue #70)
#print axioms SilicaMine.Spec.netlistXShadow_adff_hold
#print axioms SilicaMine.Spec.xControlFanoutW_w2
#print axioms SilicaMine.Spec.xControlFanoutW_w2_data_single
#print axioms SilicaMine.Spec.netlistXShadow_det_sound_w2
-- Stateful X vs timing: kernel-checked blind spot only (issue #73)
-- NOTE: the repair half xDefault_recovers_latency is KILLED: its frozen premise
-- `∀ inp t, XDefaultAt inp j (t+l) d` is unsatisfiable (it forces every stream
-- to hold a known bit), so it is intentionally NOT declared.  Two kernel-checked
-- unsatisfiability facts below certify the kill.
#print axioms SilicaMine.Spec.xShadow_eval_eq_xRunW
#print axioms SilicaMine.Spec.xTopObs_top_eq_one
#print axioms SilicaMine.Spec.xSticky_latency_nonvacuous
#print axioms SilicaMine.Spec.xSticky_blocks_latencyRefines
#print axioms SilicaMine.Spec.xDefault_recovers_latency_premise_unsat_l0
#print axioms SilicaMine.Spec.xDefault_recovers_latency_premise_unsat_l2
-- Kernel-checked closure soundness from refinement/gap witnesses (issue #74)
#print axioms SilicaMine.Spec.costRefines_reveals_mutant
#print axioms SilicaMine.Spec.survivor_iff_no_witness
#print axioms SilicaMine.Spec.closureClass
#print axioms SilicaMine.Spec.latencyRefines_reveals_mutant
#print axioms SilicaMine.Spec.closureSound_revealed_nonvacuous
#print axioms SilicaMine.Spec.closureSound_window_ambiguous_counterexample
-- Async-reset release X: reset-seeded sticky X (issue #85)
#print axioms SilicaMine.Spec.xResetRelease_blocks_latencyRefines
#print axioms SilicaMine.Spec.xResetRelease_sticky_after_step
#print axioms SilicaMine.Spec.xResetRelease_flag_clears_reg_stays_x
#print axioms SilicaMine.Spec.xResetInit_eval_one
#print axioms SilicaMine.Spec.xResetInit_eval_reg_x_all
#print axioms SilicaMine.Spec.xResetRelease_unbounded_persistence
#print axioms SilicaMine.Spec.xResetSticky_nonvacuous
-- SRAM/array read-write collision X: address-origin taint blocks sub-unity latency (issue #87)
#print axioms SilicaMine.Spec.memCollision_blocks_latencyRefines
#print axioms SilicaMine.Spec.memCollision_taints_only_target
#print axioms SilicaMine.Spec.memStep_preserves_x
#print axioms SilicaMine.Spec.memCollisionStream_reg_x_at_eval
#print axioms SilicaMine.Spec.memCollisionStream_spec_zero
#print axioms SilicaMine.Spec.memFreeStreamSpec_apply
#print axioms SilicaMine.Spec.memCollision_nonvacuous
-- Uninitialized SRAM/array X: sparse target write, persistence and latency (issue #89)
#print axioms SilicaMine.Spec.memUninit_blocks_latencyRefines
#print axioms SilicaMine.Spec.memUninit_write_initializes_only_target
#print axioms SilicaMine.Spec.memUninit_step_preserves_other_cell
#print axioms SilicaMine.Spec.memUninit_unwritten_persists
#print axioms SilicaMine.Spec.memUninit_step_preserves_initialized
#print axioms SilicaMine.Spec.memUninit_initialized_monotone
#print axioms SilicaMine.Spec.memUninitStream_uninit_at_eval
#print axioms SilicaMine.Spec.memUninitStream_spec_zero
#print axioms SilicaMine.Spec.memUninit_nonvacuous
-- Power-domain / retention boundary X: multi-phase save->off->restore taint blocks sub-unity latency (issue #90)
#print axioms SilicaMine.Spec.powerRetention_blocks_latencyRefines
#print axioms SilicaMine.Spec.powerOff_taints_known_to_x
#print axioms SilicaMine.Spec.powerOff_preserves_retained_neighbour
#print axioms SilicaMine.Spec.powerSave_sets_retention_and_shadow
#print axioms SilicaMine.Spec.powerRestore_retained_only
#print axioms SilicaMine.Spec.power_x_sticky_persistence
#print axioms SilicaMine.Spec.power_x_unbounded_persistence
#print axioms SilicaMine.Spec.powerLostStream_x_at_eval
#print axioms SilicaMine.Spec.powerLostStream_spec_zero
#print axioms SilicaMine.Spec.powerRetention_nonvacuous
-- Bus-arbitration / backpressure boundary X: stalled-withdrawal taint blocks sub-unity latency (issue #95)
#print axioms SilicaMine.Spec.busArbiter_blocks_latencyRefines
#print axioms SilicaMine.Spec.bus_backpressure_holds_grant
#print axioms SilicaMine.Spec.bus_request_withdrawal_taints_inflight
#print axioms SilicaMine.Spec.bus_x_sticky_persistence
#print axioms SilicaMine.Spec.bus_x_unbounded_persistence
#print axioms SilicaMine.Spec.busAbortStream_x_at_eval
#print axioms SilicaMine.Spec.busAbortStream_spec_zero
#print axioms SilicaMine.Spec.busFreeStreamSpec_apply
#print axioms SilicaMine.Spec.bus_x_nonvacuous
-- DFT / scan-boundary X: unknown scan-enable taint, shift bleed and persistence block sub-unity latency (issue #96)
#print axioms SilicaMine.Spec.dftScan_blocks_latencyRefines
#print axioms SilicaMine.Spec.dft_x_scan_enable_taint
#print axioms SilicaMine.Spec.dft_x_shift_bleeds_next_cell
#print axioms SilicaMine.Spec.dft_x_mode_separation
#print axioms SilicaMine.Spec.dft_functional_mode_samples_din
#print axioms SilicaMine.Spec.dft_x_sticky_persistence
#print axioms SilicaMine.Spec.dft_x_unbounded_persistence
#print axioms SilicaMine.Spec.dftXSelectStream_x_at_eval
#print axioms SilicaMine.Spec.dftXSelectStream_spec_zero
#print axioms SilicaMine.Spec.dftFreeStreamSpec_apply
#print axioms SilicaMine.Spec.dft_x_nonvacuous

-- ICG / gated-clock / glitch boundary X: latch phase taint, unknown-gclk/glitch merge and persistence block sub-unity latency (issue #99)
#print axioms SilicaMine.Spec.clockGate_blocks_latencyRefines
#print axioms SilicaMine.Spec.clock_x_icg_unknown_enable_taint
#print axioms SilicaMine.Spec.clock_x_icg_unknown_phase_taint
#print axioms SilicaMine.Spec.clock_x_unknown_gclk_taints_data
#print axioms SilicaMine.Spec.clock_x_glitch_taints_known_data
#print axioms SilicaMine.Spec.clock_x_merge_taints_only_differing_lane
#print axioms SilicaMine.Spec.clock_x_low_phase_masks_unknown_enable
#print axioms SilicaMine.Spec.clock_x_latch_holds_high_phase
#print axioms SilicaMine.Spec.clock_x_latch_clears_data_stays_x
#print axioms SilicaMine.Spec.clock_x_sticky_persistence
#print axioms SilicaMine.Spec.clock_x_unbounded_persistence
#print axioms SilicaMine.Spec.clockXStream_x_at_eval
#print axioms SilicaMine.Spec.clockXStream_spec_zero
#print axioms SilicaMine.Spec.clockFreeStreamSpec_apply
#print axioms SilicaMine.Spec.clock_x_nonvacuous
-- Async-assert / sync-deassert reset-synchronizer recovery/removal boundary X (issue #100)
#print axioms SilicaMine.Spec.resetSync_blocks_latencyRefines
#print axioms SilicaMine.Spec.resetSync_window_taints_sync0
#print axioms SilicaMine.Spec.resetSync_window_requires_pending
#print axioms SilicaMine.Spec.resetSync_unknown_release_taints_live
#print axioms SilicaMine.Spec.resetSync_unknown_release_clean_neighbour
#print axioms SilicaMine.Spec.resetSync_pending_separation
#print axioms SilicaMine.Spec.resetSync_clean_release_known
#print axioms SilicaMine.Spec.resetSync_release_pipeline_latency
#print axioms SilicaMine.Spec.reset_x_sticky_persistence
#print axioms SilicaMine.Spec.resetSync_x_unbounded_persistence
#print axioms SilicaMine.Spec.resetSyncWindowStream_x_at_eval
#print axioms SilicaMine.Spec.resetSyncWindowStream_spec_zero
#print axioms SilicaMine.Spec.resetSyncFreeStreamSpec_apply
#print axioms SilicaMine.Spec.resetSync_nonvacuous

-- Pinned Yosys prim_fifo_sync four-state X-shadow: storage $dff reset preservation (issue #115)
#print axioms SilicaMine.Spec.primFifoXShadow_known_step_compatible
#print axioms SilicaMine.Spec.primFifoXShadow_reset_keeps_storage_x
#print axioms SilicaMine.Spec.primFifoXShadow_unknown_reset_all_x
#print axioms SilicaMine.Spec.primFifoXShadow_deasserted_step_compatible

-- Pinned Yosys prim_arbiter_ppc four-state X-shadow: mask $adff reset clear / backpressure boundary (issue #116)
#print axioms SilicaMine.Spec.primArbPpcXShadow_known_step_compatible
#print axioms SilicaMine.Spec.primArbPpcXShadow_reset_clears_mask_x
#print axioms SilicaMine.Spec.primArbPpcXShadow_unknown_reset_all_x
#print axioms SilicaMine.Spec.primArbPpcXShadow_known_maskNext_compatible
#print axioms SilicaMine.Spec.primArbPpcXShadow_known_out_compatible

-- Scoped SRAM R/W-exclusive + known-write-data recovery and clause necessity (issue #113)
#print axioms SilicaMine.Spec.ScopedSramExclusive.sramScoped_unrestricted_iff
#print axioms SilicaMine.Spec.ScopedSramExclusive.sramScoped_of_latencyRefines
#print axioms SilicaMine.Spec.ScopedSramExclusive.sramScoped_mono_protocol_contravariant
#print axioms SilicaMine.Spec.ScopedSramExclusive.sramScoped_mono_error
#print axioms SilicaMine.Spec.ScopedSramExclusive.mem_scoped_reversed_protocol_orientation_counterexample
#print axioms SilicaMine.Spec.ScopedSramExclusive.mem_scoped_exclusive_run_invariant
#print axioms SilicaMine.Spec.ScopedSramExclusive.mem_scoped_exclusive_latencyRefines
#print axioms SilicaMine.Spec.ScopedSramExclusive.mem_scoped_blocks_if_admits_collision
#print axioms SilicaMine.Spec.ScopedSramExclusive.memUnknownDinStream_reg_x_at_eval
#print axioms SilicaMine.Spec.ScopedSramExclusive.memUnknownDinStream_spec_zero
#print axioms SilicaMine.Spec.ScopedSramExclusive.mem_scoped_blocks_if_admits_unknown_din
#print axioms SilicaMine.Spec.ScopedSramExclusive.mem_scoped_blocks_mono_wider_protocol
#print axioms SilicaMine.Spec.ScopedSramExclusive.mem_scoped_blocks_mono_wider_protocol_unknown_din
#print axioms SilicaMine.Spec.ScopedSramExclusive.memCollisionStream_clauses
#print axioms SilicaMine.Spec.ScopedSramExclusive.memUnknownDinStream_clauses
#print axioms SilicaMine.Spec.ScopedSramExclusive.mem_scoped_drops_exclusivity_counterexample
#print axioms SilicaMine.Spec.ScopedSramExclusive.mem_scoped_drops_known_din_counterexample
#print axioms SilicaMine.Spec.ScopedSramExclusive.sramExclusiveKnownProtocol_witness
#print axioms SilicaMine.Spec.ScopedSramExclusive.sramExclusiveKnownProtocol_rejects_collision
#print axioms SilicaMine.Spec.ScopedSramExclusive.sramExclusiveKnownProtocol_rejects_unknown_din
#print axioms SilicaMine.Spec.ScopedSramExclusive.mem_scoped_nonvacuous
#print axioms SilicaMine.Spec.ScopedSramExclusive.mem_scoped_observer_value_mismatch
#print axioms SilicaMine.Spec.ScopedSramExclusive.mem_scoped_uninit_circuit_not_recovered
#print axioms SilicaMine.Spec.ScopedSramExclusive.mem_scoped_exclusive_recovery_and_clause_necessity

-- Open-drain multi-master wired-AND arbitration: arbitrary-N prefix characterization, nonempty survivor, wire correspondence and concrete witnesses (issue #124)
#print axioms SilicaMine.Protocol.I2cArbitration.i2c_open_drain_prefix_characterization
#print axioms SilicaMine.Protocol.I2cArbitration.i2c_active_iff_prefix_le
#print axioms SilicaMine.Protocol.I2cArbitration.i2c_active_monotone
#print axioms SilicaMine.Protocol.I2cArbitration.i2c_nonempty_active
#print axioms SilicaMine.Protocol.I2cArbitration.i2c_kept_matches_wire
#print axioms SilicaMine.Protocol.I2cArbitration.i2c_wire_eq_survivor
#print axioms SilicaMine.Protocol.I2cArbitration.i2c_wire_iff_all_survivors_high
#print axioms SilicaMine.Protocol.I2cArbitration.i2c_wire_eq_prefix_min
#print axioms SilicaMine.Protocol.I2cArbitration.i2c_active_agree
#print axioms SilicaMine.Protocol.I2cArbitration.i2c_distinct_loses
#print axioms SilicaMine.Protocol.I2cArbitration.i2c_unique_survivor
#print axioms SilicaMine.Protocol.I2cArbitration.i2c_eventual_unique_survivor
#print axioms SilicaMine.Protocol.I2cArbitration.i2c_arbitration_witness
#print axioms SilicaMine.Protocol.I2cArbitration.i2c_wire_high_witness

-- Scoped power-retention retained-only + known-din recovery and clause necessity (issue #114)
#print axioms SilicaMine.Spec.ScopedPowerRetained.powerScoped_unrestricted_iff
#print axioms SilicaMine.Spec.ScopedPowerRetained.powerScoped_of_latencyRefines
#print axioms SilicaMine.Spec.ScopedPowerRetained.powerScoped_mono_protocol_contravariant
#print axioms SilicaMine.Spec.ScopedPowerRetained.powerScoped_mono_error
#print axioms SilicaMine.Spec.ScopedPowerRetained.power_scoped_reversed_protocol_orientation_counterexample
#print axioms SilicaMine.Spec.ScopedPowerRetained.powerScoped_retained_run_invariant
#print axioms SilicaMine.Spec.ScopedPowerRetained.power_scoped_retained_latencyRefines
#print axioms SilicaMine.Spec.ScopedPowerRetained.power_scoped_blocks_if_admits_lost
#print axioms SilicaMine.Spec.ScopedPowerRetained.powerUnknownDinStream_reg_x_at_eval
#print axioms SilicaMine.Spec.ScopedPowerRetained.powerUnknownDinStream_spec_zero
#print axioms SilicaMine.Spec.ScopedPowerRetained.power_scoped_blocks_if_admits_unknown_din
#print axioms SilicaMine.Spec.ScopedPowerRetained.power_scoped_blocks_mono_wider_protocol
#print axioms SilicaMine.Spec.ScopedPowerRetained.power_scoped_blocks_mono_wider_protocol_unknown_din
#print axioms SilicaMine.Spec.ScopedPowerRetained.powerLostStream_clauses
#print axioms SilicaMine.Spec.ScopedPowerRetained.powerUnknownDinStream_clauses
#print axioms SilicaMine.Spec.ScopedPowerRetained.power_scoped_drops_keep_counterexample
#print axioms SilicaMine.Spec.ScopedPowerRetained.power_scoped_drops_known_din_counterexample
#print axioms SilicaMine.Spec.ScopedPowerRetained.powerRetainedReadProtocol_witness
#print axioms SilicaMine.Spec.ScopedPowerRetained.powerRetainedReadProtocol_rejects_lost
#print axioms SilicaMine.Spec.ScopedPowerRetained.powerRetainedReadProtocol_rejects_unknown_din
#print axioms SilicaMine.Spec.ScopedPowerRetained.power_scoped_nonvacuous
#print axioms SilicaMine.Spec.ScopedPowerRetained.power_scoped_observer_value_mismatch
#print axioms SilicaMine.Spec.ScopedPowerRetained.power_scoped_reset_sticky_separation
#print axioms SilicaMine.Spec.ScopedPowerRetained.power_scoped_retained_recovery_and_clause_necessity

-- Asynchronous four-phase bundled-data handshake event-trace safety, exact reachability, phase/determinism, active payload stability, setData guard necessity and non-vacuous witnesses (issue #125)
#print axioms SilicaMine.Protocol.AsyncHandshake.hs_event_trace_safety_and_guard_adequacy
#print axioms SilicaMine.Protocol.AsyncHandshake.hs_inv_iff_reachable
#print axioms SilicaMine.Protocol.AsyncHandshake.hs_step_phase
#print axioms SilicaMine.Protocol.AsyncHandshake.hs_step_deterministic
#print axioms SilicaMine.Protocol.AsyncHandshake.hs_stable_trace_data
#print axioms SilicaMine.Protocol.AsyncHandshake.hs_trace_append
#print axioms SilicaMine.Protocol.AsyncHandshake.hs_weakened_setData_guard_breaks_capture_safety
#print axioms SilicaMine.Protocol.AsyncHandshake.hs_ack_endpoint_witness
#print axioms SilicaMine.Protocol.AsyncHandshake.hs_complete_transaction_witness
#print axioms SilicaMine.Protocol.AsyncHandshake.hs_trace_ack_captured
#print axioms SilicaMine.Protocol.AsyncHandshake.hs_bad_state_unreachable
#print axioms SilicaMine.Protocol.AsyncHandshake.hs_rejects_data_change_during_req

-- Parametric AXI4-Lite crossbar response-owner routing, owner lock/non-preemption and frozen findGrant grant spec (issue #126)
#print axioms SilicaMine.Protocol.Axi4LiteCrossbar.xbar_routing_owner_lock_and_grant_spec
#print axioms SilicaMine.Protocol.Axi4LiteCrossbar.xbar_init_inv
#print axioms SilicaMine.Protocol.Axi4LiteCrossbar.xbar_step_inv
#print axioms SilicaMine.Protocol.Axi4LiteCrossbar.xbar_run_inv
#print axioms SilicaMine.Protocol.Axi4LiteCrossbar.xbar_busy_lock_until_resp
#print axioms SilicaMine.Protocol.Axi4LiteCrossbar.xbar_resp_is_completed_owner
#print axioms SilicaMine.Protocol.Axi4LiteCrossbar.xbar_nonpreempt_response_to_locked_owner
#print axioms SilicaMine.Protocol.Axi4LiteCrossbar.xbar_idle_grant_spec
#print axioms SilicaMine.Protocol.Axi4LiteCrossbar.xbar_idle_no_req_stays_idle
#print axioms SilicaMine.Protocol.Axi4LiteCrossbar.xbar_response_exactly_one
#print axioms SilicaMine.Protocol.Axi4LiteCrossbar.xbar_response_routes_to_owner
#print axioms SilicaMine.Protocol.Axi4LiteCrossbar.xbar_witness

-- Scoped Recovery A1: additive ScopedLatencyRefines interface, reset-synchronizer clean-release recovery and clause-wise necessity witnesses (issue #112)
#print axioms SilicaMine.Spec.resetSync_scoped_clean_release_and_nearEdge_sharpness
#print axioms SilicaMine.Spec.scopedLatencyRefines_unrestricted_iff
#print axioms SilicaMine.Spec.latencyRefines_to_scopedLatencyRefines
#print axioms SilicaMine.Spec.scopedLatencyRefines_mono_protocol
#print axioms SilicaMine.Spec.scopedLatencyRefines_mono_error
#print axioms SilicaMine.Spec.resetSync_scoped_clean_release_latencyRefines
#print axioms SilicaMine.Spec.resetSync_scoped_blocks_if_admits_window
#print axioms SilicaMine.Spec.resetSyncNearEdgeOnlyStream_clauses
#print axioms SilicaMine.Spec.resetSync_scoped_blocks_if_admits_nearEdge_only
#print axioms SilicaMine.Spec.resetSync_drops_nearEdge_counterexample
#print axioms SilicaMine.Spec.resetSyncArstOnlyStream_clauses
#print axioms SilicaMine.Spec.resetSync_scoped_blocks_if_admits_arst_only
#print axioms SilicaMine.Spec.resetSync_drops_arst_counterexample
#print axioms SilicaMine.Spec.resetSyncDinOnlyStream_clauses
#print axioms SilicaMine.Spec.resetSync_scoped_blocks_if_admits_din_only
#print axioms SilicaMine.Spec.resetSync_drops_din_counterexample
#print axioms SilicaMine.Spec.resetSyncCleanProtocol_witness
#print axioms SilicaMine.Spec.resetSyncCleanProtocol_rejects_window
#print axioms SilicaMine.Spec.resetSync_scoped_nonvacuous

-- Pinned prim_fifo_sync X-shadow write-before-read scoped recovery and X-aware bridge (issue #146)
#print axioms SilicaMine.Spec.primFifoXBridge_clean_inv_after_reset
#print axioms SilicaMine.Spec.primFifoXBridge_clean_inv_step
#print axioms SilicaMine.Spec.primFifoXBridge_clean_reset_output_known
#print axioms SilicaMine.Spec.primFifoXBridge_clean_out_compatible
#print axioms SilicaMine.Spec.primFifoXBridge_clean_recovery
#print axioms SilicaMine.Spec.primFifoXBridge_unknown_reset_obs_failure

-- Parametric AXI4-Lite crossbar liveness: fair-slave eventual response and persistent-request eventual service (issue #147)
#print axioms SilicaMine.Protocol.Axi4LiteCrossbarLiveness.xbar_persistent_eventually_served
#print axioms SilicaMine.Protocol.Axi4LiteCrossbarLiveness.xbar_busy_eventually_response
#print axioms SilicaMine.Protocol.Axi4LiteCrossbarLiveness.xbar_fair_witness_is_fair
#print axioms SilicaMine.Protocol.Axi4LiteCrossbarLiveness.xbar_fair_witness_serves_both
#print axioms SilicaMine.Protocol.Axi4LiteCrossbarLiveness.xbar_unfair_not_fair
#print axioms SilicaMine.Protocol.Axi4LiteCrossbarLiveness.xbar_unfair_slave_no_mresp0

-- OpenTitan prim_fifo_sync Secure=1 multi-module secure-counter external RTL link (issue #148)
#print axioms SilicaMine.Spec.secureFifo_secure_bridge
#print axioms SilicaMine.Spec.secureFifo_err_zero_of_reachable
#print axioms SilicaMine.Spec.secureFifo_one_step_projection
#print axioms SilicaMine.Spec.primFifoSecure_pin_binding
