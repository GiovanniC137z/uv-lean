import UV.CriticalWilsonLogBound

/-! The matrix gradient itself is in the skew Hilbert–Schmidt class and has squared norm at most twice the full spectral deficit. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.CriticalWilson.LogDeficit

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.WilsonCharge UV.CellSpectrum UV.HeatLinkMarks
open scoped ComplexInnerProductSpace NNReal
variable {I : Type}


variable {a : HSKernel I}

theorem Skew.gradient_skew (h : Skew a) : Skew (gradient a) := by
  have l : Skew (correction a - dagger (correction a)) := by
    unfold Skew
    rw [map_sub,show op (dagger (correction a)) = star (op (correction a)) from dagger_op _,
      star_sub,star_star,neg_sub]
  rw [LogDeficit.gradient,sub_eq_add_neg,←neg_smul]
  exact h.line l _

variable [DecidableEq I]

theorem Skew.size (h : Skew a) : ‖gradient a‖^2 ≤ 2*Q a := by
  by_cases z : gradient a = 0
  · simpa only [z,norm_zero,zero_pow (by decide : (2:ℕ)≠0)] using
      mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (Q_nn a)
  have p := norm_pos_iff.mpr z
  have b := h.bound h.gradient_skew
  rw [h.pair h.gradient_skew,←pair_re,real_inner_self_eq_norm_sq,abs_of_nonneg (by positivity)] at b
  have d : ‖gradient a‖ ≤ √2*√(Q a) := by
    apply le_of_mul_le_mul_right _ p
    linarith only [b]
  apply (pow_le_pow_left₀ p.le d 2).trans_eq
  rw [mul_pow,sq_sqrt (Q_nn a),sq_sqrt (by norm_num : 0 ≤ (2:ℝ))]


end UV.CriticalWilson.LogDeficit
