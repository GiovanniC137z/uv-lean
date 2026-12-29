import UV.PhotonLimitCompareSheet

/-! The Gauss primitive on a half-slab uses the odd part of the scalar white noise. Its normalization preserves the entire interval covariance, including overlaps. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
namespace Join

theorem gate_sub (c t s:ℝ):gate c t-gate c s=gate s t:=by
  apply clockBasis.repr.injective
  ext i
  simp only [HilbertBasis.repr_apply_apply,inner_sub_right,gate_sound]
  rw [primitive_move c t (sound_cont i),primitive_move c s (sound_cont i),
    primitive_move s t (sound_cont i)]
  ring

theorem overlap (c t u:ℝ):
    ⟪gate c t,gate c u⟫=(|t-c|+|u-c|-|t-u|)/2:=by
  have a:=norm_sub_sq_real (gate c t) (gate c u)
  rw [gate_sub,gate_sq,gate_sq,gate_sq] at a
  linarith

def flipGate (s:ℝ):Signal:=(√2)⁻¹ • (gate 0 s+gate 0 (-s))

theorem flip_pair {s t:ℝ} (a:0≤s) (b:0≤t):
    ⟪flipGate s,flipGate t⟫=(s+t-|s-t|)/2:=by
  simp only [flipGate,real_inner_smul_left,real_inner_smul_right,inner_add_left,
    inner_add_right,overlap,sub_zero,abs_neg,abs_of_nonneg a,abs_of_nonneg b,
    sub_neg_eq_add,show -s-t= -(s+t) by ring,show -s+t= -(s-t) by ring,
    abs_of_nonneg (add_nonneg a b)]
  rw [←mul_add,←mul_assoc,←sq,inv_pow,Real.sq_sqrt (by norm_num)]
  ring

end Join
end UV.PhotonLimit
