import SilicaMine.Spec.YosysArbiter

/-!
# Mutant `indep_neg_complement` -- must FAIL to compile

Mutation: the `$neg` cell `-a` is replaced by the bitwise complement
`~~~a` (i.e. `-a - 1`).  At `ptr = 0`, `req = 1` (bit 0), the correct
scan finds the request at `m = 0`, grants `1 << 0 = 1` and moves the
pointer to `1`; the mutant grants `1 << 1 = 2` (`~~~0 = -1`), so the
grant word differs while the pointer update is unchanged.

This mutant was authored at Stage 4 by the reviewer from the frozen contract
and the generated `step` body only (not from the implementer's mutants).  The
equation below is the `gStep_state` obligation at the refuting witness, so it
is false for the mutant and `decide` must reject it.
-/

set_option autoImplicit false

namespace YosysArbiterAudit

open SilicaMine.Spec
open SilicaMine.Spec.Gen.ArbiterN4
open SilicaMine.Spec.ArbiterLink

/-- The emitted cone with the mutation; reset is deasserted (comb only). -/
def badStep (s : GArbState) (i : BitVec 4) : GArbState :=
  let c__add_rtl_rr_arbiter_sv_29_157 : BitVec 32 := (BitVec.zeroExtend 32 s.ptr) + (0 : BitVec 32)
  let c__add_rtl_rr_arbiter_sv_29_179 : BitVec 32 := (BitVec.zeroExtend 32 s.ptr) + (1 : BitVec 32)
  let c__add_rtl_rr_arbiter_sv_29_201 : BitVec 32 := (BitVec.zeroExtend 32 s.ptr) + (2 : BitVec 32)
  let c__add_rtl_rr_arbiter_sv_29_223 : BitVec 32 := (BitVec.zeroExtend 32 s.ptr) + (3 : BitVec 32)
  let c__mod_rtl_rr_arbiter_sv_29_158 : BitVec 32 := c__add_rtl_rr_arbiter_sv_29_157.umod (4 : BitVec 32)
  let c__add_rtl_rr_arbiter_sv_32_176 : BitVec 32 := c__mod_rtl_rr_arbiter_sv_29_158 + (1 : BitVec 32)
  let c__mod_rtl_rr_arbiter_sv_29_180 : BitVec 32 := c__add_rtl_rr_arbiter_sv_29_179.umod (4 : BitVec 32)
  let c__add_rtl_rr_arbiter_sv_32_198 : BitVec 32 := c__mod_rtl_rr_arbiter_sv_29_180 + (1 : BitVec 32)
  let c__mod_rtl_rr_arbiter_sv_29_202 : BitVec 32 := c__add_rtl_rr_arbiter_sv_29_201.umod (4 : BitVec 32)
  let c__add_rtl_rr_arbiter_sv_32_220 : BitVec 32 := c__mod_rtl_rr_arbiter_sv_29_202 + (1 : BitVec 32)
  let c__mod_rtl_rr_arbiter_sv_29_224 : BitVec 32 := c__add_rtl_rr_arbiter_sv_29_223.umod (4 : BitVec 32)
  let c__add_rtl_rr_arbiter_sv_32_242 : BitVec 32 := c__mod_rtl_rr_arbiter_sv_29_224 + (1 : BitVec 32)
  let c__sub_rtl_rr_arbiter_sv_0_169 : BitVec 33 := (BitVec.signExtend 33 c__mod_rtl_rr_arbiter_sv_29_158) - (BitVec.signExtend 33 (0 : BitVec 32))
  let c__neg_rtl_rr_arbiter_sv_0_170 : BitVec 33 := ~~~c__sub_rtl_rr_arbiter_sv_0_169
  let c__shift_rtl_rr_arbiter_sv_0_171 : BitVec 4 := (if c__neg_rtl_rr_arbiter_sv_0_170.toInt >= 0 then (BitVec.zeroExtend 4 (1 : BitVec 1)) >>> c__neg_rtl_rr_arbiter_sv_0_170.toNat else (BitVec.zeroExtend 4 (1 : BitVec 1)) <<< (-c__neg_rtl_rr_arbiter_sv_0_170).toNat)
  let c__shiftx_rtl_rr_arbiter_sv_0_160 : BitVec 1 := (BitVec.setWidth 1 (if c__mod_rtl_rr_arbiter_sv_29_158.toInt >= 0 then i >>> c__mod_rtl_rr_arbiter_sv_29_158.toNat else i <<< (-c__mod_rtl_rr_arbiter_sv_29_158).toNat))
  let c__procmux_308 : BitVec 4 := (if c__shiftx_rtl_rr_arbiter_sv_0_160.getLsbD 0 then c__shift_rtl_rr_arbiter_sv_0_171 else (0 : BitVec 4))
  let c__sub_rtl_rr_arbiter_sv_0_188 : BitVec 33 := (BitVec.signExtend 33 c__mod_rtl_rr_arbiter_sv_29_180) - (BitVec.signExtend 33 (0 : BitVec 32))
  let c__neg_rtl_rr_arbiter_sv_0_189 : BitVec 33 := ~~~c__sub_rtl_rr_arbiter_sv_0_188
  let c__shift_rtl_rr_arbiter_sv_0_190 : BitVec 4 := (if c__neg_rtl_rr_arbiter_sv_0_189.toInt >= 0 then (BitVec.zeroExtend 4 (1 : BitVec 1)) >>> c__neg_rtl_rr_arbiter_sv_0_189.toNat else (BitVec.zeroExtend 4 (1 : BitVec 1)) <<< (-c__neg_rtl_rr_arbiter_sv_0_189).toNat)
  let c__not_rtl_rr_arbiter_sv_0_194 : BitVec 4 := ~~~c__shift_rtl_rr_arbiter_sv_0_190
  let c__and_rtl_rr_arbiter_sv_0_195 : BitVec 4 := c__procmux_308 &&& c__not_rtl_rr_arbiter_sv_0_194
  let c__sub_rtl_rr_arbiter_sv_0_191 : BitVec 33 := (BitVec.signExtend 33 c__mod_rtl_rr_arbiter_sv_29_180) - (BitVec.signExtend 33 (0 : BitVec 32))
  let c__neg_rtl_rr_arbiter_sv_0_192 : BitVec 33 := ~~~c__sub_rtl_rr_arbiter_sv_0_191
  let c__shift_rtl_rr_arbiter_sv_0_193 : BitVec 4 := (if c__neg_rtl_rr_arbiter_sv_0_192.toInt >= 0 then (BitVec.zeroExtend 4 (1 : BitVec 1)) >>> c__neg_rtl_rr_arbiter_sv_0_192.toNat else (BitVec.zeroExtend 4 (1 : BitVec 1)) <<< (-c__neg_rtl_rr_arbiter_sv_0_192).toNat)
  let c__or_rtl_rr_arbiter_sv_0_196 : BitVec 4 := c__and_rtl_rr_arbiter_sv_0_195 ||| c__shift_rtl_rr_arbiter_sv_0_193
  let c__procmux_302 : BitVec 1 := (if c__shiftx_rtl_rr_arbiter_sv_0_160.getLsbD 0 then (1 : BitVec 1) else (0 : BitVec 1))
  let c__logic_not_rtl_rr_arbiter_sv_30_181 : BitVec 1 := (if c__procmux_302 = 0 then (1 : BitVec 1) else 0)
  let c__shiftx_rtl_rr_arbiter_sv_0_182 : BitVec 1 := (BitVec.setWidth 1 (if c__mod_rtl_rr_arbiter_sv_29_180.toInt >= 0 then i >>> c__mod_rtl_rr_arbiter_sv_29_180.toNat else i <<< (-c__mod_rtl_rr_arbiter_sv_29_180).toNat))
  let c__logic_and_rtl_rr_arbiter_sv_30_183 : BitVec 1 := (if (c__logic_not_rtl_rr_arbiter_sv_30_181 != 0) && (c__shiftx_rtl_rr_arbiter_sv_0_182 != 0) then (1 : BitVec 1) else 0)
  let c__procmux_290 : BitVec 4 := (if c__logic_and_rtl_rr_arbiter_sv_30_183.getLsbD 0 then c__or_rtl_rr_arbiter_sv_0_196 else c__procmux_308)
  let c__sub_rtl_rr_arbiter_sv_0_210 : BitVec 33 := (BitVec.signExtend 33 c__mod_rtl_rr_arbiter_sv_29_202) - (BitVec.signExtend 33 (0 : BitVec 32))
  let c__neg_rtl_rr_arbiter_sv_0_211 : BitVec 33 := ~~~c__sub_rtl_rr_arbiter_sv_0_210
  let c__shift_rtl_rr_arbiter_sv_0_212 : BitVec 4 := (if c__neg_rtl_rr_arbiter_sv_0_211.toInt >= 0 then (BitVec.zeroExtend 4 (1 : BitVec 1)) >>> c__neg_rtl_rr_arbiter_sv_0_211.toNat else (BitVec.zeroExtend 4 (1 : BitVec 1)) <<< (-c__neg_rtl_rr_arbiter_sv_0_211).toNat)
  let c__not_rtl_rr_arbiter_sv_0_216 : BitVec 4 := ~~~c__shift_rtl_rr_arbiter_sv_0_212
  let c__and_rtl_rr_arbiter_sv_0_217 : BitVec 4 := c__procmux_290 &&& c__not_rtl_rr_arbiter_sv_0_216
  let c__sub_rtl_rr_arbiter_sv_0_213 : BitVec 33 := (BitVec.signExtend 33 c__mod_rtl_rr_arbiter_sv_29_202) - (BitVec.signExtend 33 (0 : BitVec 32))
  let c__neg_rtl_rr_arbiter_sv_0_214 : BitVec 33 := ~~~c__sub_rtl_rr_arbiter_sv_0_213
  let c__shift_rtl_rr_arbiter_sv_0_215 : BitVec 4 := (if c__neg_rtl_rr_arbiter_sv_0_214.toInt >= 0 then (BitVec.zeroExtend 4 (1 : BitVec 1)) >>> c__neg_rtl_rr_arbiter_sv_0_214.toNat else (BitVec.zeroExtend 4 (1 : BitVec 1)) <<< (-c__neg_rtl_rr_arbiter_sv_0_214).toNat)
  let c__or_rtl_rr_arbiter_sv_0_218 : BitVec 4 := c__and_rtl_rr_arbiter_sv_0_217 ||| c__shift_rtl_rr_arbiter_sv_0_215
  let c__procmux_284 : BitVec 1 := (if c__logic_and_rtl_rr_arbiter_sv_30_183.getLsbD 0 then (1 : BitVec 1) else c__procmux_302)
  let c__logic_not_rtl_rr_arbiter_sv_30_203 : BitVec 1 := (if c__procmux_284 = 0 then (1 : BitVec 1) else 0)
  let c__shiftx_rtl_rr_arbiter_sv_0_204 : BitVec 1 := (BitVec.setWidth 1 (if c__mod_rtl_rr_arbiter_sv_29_202.toInt >= 0 then i >>> c__mod_rtl_rr_arbiter_sv_29_202.toNat else i <<< (-c__mod_rtl_rr_arbiter_sv_29_202).toNat))
  let c__logic_and_rtl_rr_arbiter_sv_30_205 : BitVec 1 := (if (c__logic_not_rtl_rr_arbiter_sv_30_203 != 0) && (c__shiftx_rtl_rr_arbiter_sv_0_204 != 0) then (1 : BitVec 1) else 0)
  let c__procmux_272 : BitVec 4 := (if c__logic_and_rtl_rr_arbiter_sv_30_205.getLsbD 0 then c__or_rtl_rr_arbiter_sv_0_218 else c__procmux_290)
  let c__sub_rtl_rr_arbiter_sv_0_232 : BitVec 33 := (BitVec.signExtend 33 c__mod_rtl_rr_arbiter_sv_29_224) - (BitVec.signExtend 33 (0 : BitVec 32))
  let c__neg_rtl_rr_arbiter_sv_0_233 : BitVec 33 := ~~~c__sub_rtl_rr_arbiter_sv_0_232
  let c__shift_rtl_rr_arbiter_sv_0_234 : BitVec 4 := (if c__neg_rtl_rr_arbiter_sv_0_233.toInt >= 0 then (BitVec.zeroExtend 4 (1 : BitVec 1)) >>> c__neg_rtl_rr_arbiter_sv_0_233.toNat else (BitVec.zeroExtend 4 (1 : BitVec 1)) <<< (-c__neg_rtl_rr_arbiter_sv_0_233).toNat)
  let c__not_rtl_rr_arbiter_sv_0_238 : BitVec 4 := ~~~c__shift_rtl_rr_arbiter_sv_0_234
  let c__and_rtl_rr_arbiter_sv_0_239 : BitVec 4 := c__procmux_272 &&& c__not_rtl_rr_arbiter_sv_0_238
  let c__eq_rtl_rr_arbiter_sv_32_175 : BitVec 1 := (if c__mod_rtl_rr_arbiter_sv_29_158 = (3 : BitVec 32) then (1 : BitVec 1) else 0)
  let c__eq_rtl_rr_arbiter_sv_32_197 : BitVec 1 := (if c__mod_rtl_rr_arbiter_sv_29_180 = (3 : BitVec 32) then (1 : BitVec 1) else 0)
  let c__eq_rtl_rr_arbiter_sv_32_219 : BitVec 1 := (if c__mod_rtl_rr_arbiter_sv_29_202 = (3 : BitVec 32) then (1 : BitVec 1) else 0)
  let c__eq_rtl_rr_arbiter_sv_32_241 : BitVec 1 := (if c__mod_rtl_rr_arbiter_sv_29_224 = (3 : BitVec 32) then (1 : BitVec 1) else 0)
  let c__procmux_266 : BitVec 1 := (if c__logic_and_rtl_rr_arbiter_sv_30_205.getLsbD 0 then (1 : BitVec 1) else c__procmux_284)
  let c__logic_not_rtl_rr_arbiter_sv_30_225 : BitVec 1 := (if c__procmux_266 = 0 then (1 : BitVec 1) else 0)
  let c__shiftx_rtl_rr_arbiter_sv_0_226 : BitVec 1 := (BitVec.setWidth 1 (if c__mod_rtl_rr_arbiter_sv_29_224.toInt >= 0 then i >>> c__mod_rtl_rr_arbiter_sv_29_224.toNat else i <<< (-c__mod_rtl_rr_arbiter_sv_29_224).toNat))
  let c__logic_and_rtl_rr_arbiter_sv_30_227 : BitVec 1 := (if (c__logic_not_rtl_rr_arbiter_sv_30_225 != 0) && (c__shiftx_rtl_rr_arbiter_sv_0_226 != 0) then (1 : BitVec 1) else 0)
  let c__sub_rtl_rr_arbiter_sv_0_235 : BitVec 33 := (BitVec.signExtend 33 c__mod_rtl_rr_arbiter_sv_29_224) - (BitVec.signExtend 33 (0 : BitVec 32))
  let c__neg_rtl_rr_arbiter_sv_0_236 : BitVec 33 := ~~~c__sub_rtl_rr_arbiter_sv_0_235
  let c__shift_rtl_rr_arbiter_sv_0_237 : BitVec 4 := (if c__neg_rtl_rr_arbiter_sv_0_236.toInt >= 0 then (BitVec.zeroExtend 4 (1 : BitVec 1)) >>> c__neg_rtl_rr_arbiter_sv_0_236.toNat else (BitVec.zeroExtend 4 (1 : BitVec 1)) <<< (-c__neg_rtl_rr_arbiter_sv_0_236).toNat)
  let c__or_rtl_rr_arbiter_sv_0_240 : BitVec 4 := c__and_rtl_rr_arbiter_sv_0_239 ||| c__shift_rtl_rr_arbiter_sv_0_237
  let c__ternary_rtl_rr_arbiter_sv_32_178 : BitVec 32 := (if c__eq_rtl_rr_arbiter_sv_32_175.getLsbD 0 then (0 : BitVec 32) else (BitVec.ofNat 32 ((if c__add_rtl_rr_arbiter_sv_32_176.getLsbD 0 then 2^0 else 0) + (if c__add_rtl_rr_arbiter_sv_32_176.getLsbD 1 then 2^1 else 0))))
  let c__procmux_305 : BitVec 2 := (if c__shiftx_rtl_rr_arbiter_sv_0_160.getLsbD 0 then (BitVec.ofNat 2 ((if c__ternary_rtl_rr_arbiter_sv_32_178.getLsbD 0 then 2^0 else 0) + (if c__ternary_rtl_rr_arbiter_sv_32_178.getLsbD 1 then 2^1 else 0))) else s.ptr)
  let c__ternary_rtl_rr_arbiter_sv_32_200 : BitVec 32 := (if c__eq_rtl_rr_arbiter_sv_32_197.getLsbD 0 then (0 : BitVec 32) else (BitVec.ofNat 32 ((if c__add_rtl_rr_arbiter_sv_32_198.getLsbD 0 then 2^0 else 0) + (if c__add_rtl_rr_arbiter_sv_32_198.getLsbD 1 then 2^1 else 0))))
  let c__procmux_287 : BitVec 2 := (if c__logic_and_rtl_rr_arbiter_sv_30_183.getLsbD 0 then (BitVec.ofNat 2 ((if c__ternary_rtl_rr_arbiter_sv_32_200.getLsbD 0 then 2^0 else 0) + (if c__ternary_rtl_rr_arbiter_sv_32_200.getLsbD 1 then 2^1 else 0))) else c__procmux_305)
  let c__ternary_rtl_rr_arbiter_sv_32_222 : BitVec 32 := (if c__eq_rtl_rr_arbiter_sv_32_219.getLsbD 0 then (0 : BitVec 32) else (BitVec.ofNat 32 ((if c__add_rtl_rr_arbiter_sv_32_220.getLsbD 0 then 2^0 else 0) + (if c__add_rtl_rr_arbiter_sv_32_220.getLsbD 1 then 2^1 else 0))))
  let c__procmux_269 : BitVec 2 := (if c__logic_and_rtl_rr_arbiter_sv_30_205.getLsbD 0 then (BitVec.ofNat 2 ((if c__ternary_rtl_rr_arbiter_sv_32_222.getLsbD 0 then 2^0 else 0) + (if c__ternary_rtl_rr_arbiter_sv_32_222.getLsbD 1 then 2^1 else 0))) else c__procmux_287)
  let c__ternary_rtl_rr_arbiter_sv_32_244 : BitVec 32 := (if c__eq_rtl_rr_arbiter_sv_32_241.getLsbD 0 then (0 : BitVec 32) else (BitVec.ofNat 32 ((if c__add_rtl_rr_arbiter_sv_32_242.getLsbD 0 then 2^0 else 0) + (if c__add_rtl_rr_arbiter_sv_32_242.getLsbD 1 then 2^1 else 0))))
  let c__procmux_251 : BitVec 2 := (if c__logic_and_rtl_rr_arbiter_sv_30_227.getLsbD 0 then (BitVec.ofNat 2 ((if c__ternary_rtl_rr_arbiter_sv_32_244.getLsbD 0 then 2^0 else 0) + (if c__ternary_rtl_rr_arbiter_sv_32_244.getLsbD 1 then 2^1 else 0))) else c__procmux_269)
  let c__procmux_254 : BitVec 4 := (if c__logic_and_rtl_rr_arbiter_sv_30_227.getLsbD 0 then c__or_rtl_rr_arbiter_sv_0_240 else c__procmux_272)
  { ptr := c__procmux_251,
    grant := c__procmux_254 }

/-- The refuting witness. -/
theorem indep_neg_complement :
    toRtl (badStep { ptr := 0, grant := 0 } 1) =
      rtlArbiterStep (toRtl { ptr := 0, grant := 0 })
        (arbInputOfBits 1) := by
  decide

end YosysArbiterAudit
