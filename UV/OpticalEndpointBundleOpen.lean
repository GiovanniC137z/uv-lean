import UV.OpticalEndpointBundleChain

/-! Absolute integration of every internal carrier variable on an open chain and exact reconstruction of its signed matrix element. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace Magnetic


variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {Z:Type} [MeasurableSpace Z] {ν:Measure Z}

variable [CompleteSpace H]
variable {I:Type} [Countable I] {b:HilbertBasis I ℂ H}
variable {w:Waves Z H} {μ:Measure Z} [SFinite μ]
variable {Y:Type} [MeasurableSpace Y] {ρ:Measure Y} [SFinite ρ]
    {G:H→L[ℂ]H} {F:H→H→Y→ℂ} {C:ℝ≥0∞}
variable (t:w.tight μ)
include t

theorem Chain.absolute (q:Chain w μ b ρ G F C) (x y:H) :
    (∫⁻ z,‖F x y z‖ₑ ∂ρ)≤C*‖x‖ₑ*‖y‖ₑ := by
  induction q generalizing x with
  | gap =>
    simp only [enorm_mul,one_mul]
    exact two_squares ((stronglyMeasurable_const.inner w.m).measurable.enorm)
      (w.coeff_m y).enorm (Waves.left_square t x).le (Waves.right_square t y).le
  | @next Y _ ρ _ G F C D T h d q ih =>
    have a:=two_squares (f:=fun z=>‖⟪x,w.ψ z⟫‖ₑ) (g:=fun z=>‖T.adjoint (w.ψ z)‖ₑ)
      ((stronglyMeasurable_const.inner w.m).measurable.enorm)
      (T.adjoint.continuous.comp_stronglyMeasurable w.m).enorm
      (Waves.left_square t x).le (w.operator_square b μ t (h.flip b))
    refine (lintegral_prod_le _).trans ?_
    calc
      _ ≤ ∫⁻ z,(‖⟪x,w.ψ z⟫‖ₑ*‖T.adjoint (w.ψ z)‖ₑ)*(C*‖y‖ₑ) ∂μ := by
        refine lintegral_mono fun z=>?_
        simp only [enorm_mul]
        rw [lintegral_const_mul' _ _ enorm_ne_top]
        exact (mul_le_mul' le_rfl (ih _)).trans_eq (by ac_rfl)
      _ ≤ _ := by
        rw [lintegral_mul_const' _ _ (ENNReal.mul_ne_top q.finite enorm_ne_top)]
        exact (mul_le_mul' a le_rfl).trans_eq (by ac_rfl)

theorem Chain.integrable (q:Chain w μ b ρ G F C) (x y:H) : Integrable (F x y) ρ := by
  refine ⟨(q.meas stronglyMeasurable_const stronglyMeasurable_const
    measurable_id).aestronglyMeasurable,?_⟩
  exact (q.absolute t x y).trans_lt (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top q.finite enorm_ne_top) enorm_ne_top))

theorem Chain.sewn (q:Chain w μ b ρ G F C) (x y:H) :
    (∫ z,F x y z ∂ρ)=⟪x,G y⟫ := by
  induction q generalizing x with
  | gap=>exact (w.sew μ t x y).2
  | @next Y _ ρ _ G F C D T h d q ih =>
    rw [integral_prod _ ((Chain.next T h d q).integrable t x y)]
    simp_rw [integral_const_mul,ih,ContinuousLinearMap.adjoint_inner_left]
    exact (w.sew μ t x (T (G y))).2


end Magnetic

end UV.OpticalMoment
