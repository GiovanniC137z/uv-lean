import UV.OpticalEndpointHopCoefficients

/-! The integral row contraction is uniform even at the cut. Each new unmarked flip costs at most twice the absolute hopping strength divided by the onsite mass. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable (M : Model false)
open Hopping
open Flow
variable {V:ℝ→ℂ}


def rowKernel (V:ℝ→ℂ) (i:Bool) (t r:ℝ) := M.bareSlot i t r*flipEntry i (V r)

theorem rowKernel_m (v:Continuous V) (i:Bool) (t:ℝ) :
    Measurable (M.rowKernel V i t) := by
  have e : Measurable (fun r=>flipEntry i (V r)) := by
    cases i
    · exact v.measurable
    · exact continuous_star.measurable.comp v.measurable
  exact (M.bareSlot_m i measurable_const measurable_id).mul e

theorem rowKernel_le (b:∀ r,‖V r‖≤|M.g|) (i:Bool) (t r:ℝ) :
    ‖M.rowKernel V i t r‖≤M.bareDecay r t*|M.g| := by
  rw [rowKernel,norm_mul,flip_price,show M.bareDecay r t=M.bareDecay t r by
    simp only [bareDecay,abs_sub_comm r t]]
  exact mul_le_mul (M.bareSlot_le _ _ _) (b r) (norm_nonneg _) (M.bareDecay_range _ _).1.le

theorem rowIntegral (v:Continuous V) (b:∀ r,‖V r‖≤|M.g|) (i:Bool) (t:ℝ)
    {H:ℝ→ℂ} (m:Measurable H) (C:ℝ) (a:∀ r∈Icc 0 M.T,‖H r‖≤C) :
    Integrable (fun r=>M.rowKernel V i t r*H r) M.slab := by
  apply Integrable.of_bound ((M.rowKernel_m v i t).mul m).aestronglyMeasurable (|M.g| * C)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  rw [norm_mul]
  exact mul_le_mul ((M.rowKernel_le b i t r).trans
    (mul_le_of_le_one_left (abs_nonneg _) (M.bareDecay_range _ _).2))
      (a r (Ioc_subset_Icc_self hr)) (norm_nonneg _) (abs_nonneg _)

theorem row_norm (b:∀ r,‖V r‖≤|M.g|) (i:Bool) (t:ℝ)
    (H:ℝ→ℂ) {C:ℝ} (c:0≤C) (a:∀ᵐ r ∂M.slab,‖H r‖≤C) :
    ‖∫ r,M.rowKernel V i t r*H r ∂M.slab‖≤C*M.smallRatio := by
  have d:Measurable (fun r=>M.bareDecay r t) :=
    (measurable_const.mul (measurable_id.sub measurable_const).abs).exp
  have e:Integrable (fun r=>M.bareDecay r t) M.slab :=
    Integrable.of_bound d.aestronglyMeasurable 1 (ae_of_all _ fun r=>by
      rw [Real.norm_of_nonneg (M.bareDecay_range _ _).1.le]
      exact (M.bareDecay_range _ _).2)
  have w:=M.bareDecay_int t
  have g:=M.hm
  rw [←ofReal_integral_eq_lintegral_ofReal e
    (ae_of_all _ fun r=>(M.bareDecay_range _ _).1.le),ENNReal.ofReal_le_ofReal_iff
      (by positivity)] at w
  refine (norm_integral_le_of_norm_le ((e.mul_const |M.g|).mul_const C) ?_).trans ?_
  · filter_upwards [a] with r hr
    rw [norm_mul]
    exact mul_le_mul (M.rowKernel_le b _ _ _) hr (norm_nonneg _)
      (mul_nonneg (M.bareDecay_range _ _).1.le (abs_nonneg _))
  rw [integral_mul_const,integral_mul_const]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w (abs_nonneg _)) c).trans_eq ?_
  unfold smallRatio
  ring

end Model

end UV.OpticalMoment
