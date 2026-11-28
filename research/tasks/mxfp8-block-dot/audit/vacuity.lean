import SilicaMine.Approx.MXFP8

open SilicaMine.Approx

-- 1) Non-trivial concrete witness: two k=2 MXFP8 blocks with distinct E8M0 shared scales.
def sampleBlockA : MXBlock 2 where
  scale := BitVec.ofNat 8 128  -- 2^(128 - 127) = 2
  elems := fun _ => BitVec.ofNat 8 (7 * 8 + 0)  -- E4M3 value 1.0

def sampleBlockB : MXBlock 2 where
  scale := BitVec.ofNat 8 129  -- 2^(129 - 127) = 4
  elems := fun _ => BitVec.ofNat 8 (7 * 8 + 0)  -- E4M3 value 1.0

-- 2) Theorem instantiates to a concrete non-vacuous equality on sampleBlockA/B.
example : mxBlockDot sampleBlockA sampleBlockB = mxFactoredDot sampleBlockA sampleBlockB :=
  mxBlockDot_eq_factored sampleBlockA sampleBlockB

-- 3) Verify E8M0 shared scale positivity & exponent addition on concrete scales.
example : 0 < e8m0ToReal (BitVec.ofNat 8 128) :=
  e8m0ToReal_pos (BitVec.ofNat 8 128)

example : e8m0ToReal (BitVec.ofNat 8 128) * e8m0ToReal (BitVec.ofNat 8 129) =
    (2 : ℝ) ^ (((BitVec.ofNat 8 128).toNat : ℤ) + ((BitVec.ofNat 8 129).toNat : ℤ) - 254) :=
  e8m0ToReal_mul (BitVec.ofNat 8 128) (BitVec.ofNat 8 129)
