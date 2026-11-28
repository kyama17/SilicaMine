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

-- Round-robin arbiter
#print axioms SilicaMine.Protocol.arbiter_onehot0
#print axioms SilicaMine.Protocol.arbiter_grant_implies_req
#print axioms SilicaMine.Protocol.arbiter_work_conserving
#print axioms SilicaMine.Protocol.arbiter_starvation_free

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
#print axioms SilicaMine.Approx.approxMul_toNat
#print axioms SilicaMine.Approx.approxMul_error_bound
