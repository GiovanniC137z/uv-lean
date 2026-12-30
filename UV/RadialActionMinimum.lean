import UV.RadialCompletion

/-! The endpoint slope is a preparation datum. Taking the lower
endpoint to the tip leaves a sharp constant and a positive remainder. -/
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace UV.WeightedRadialCurvatureSource
open AbsoluteContinuity WeightedRadialCurvature

variable {f g : ℝ → ℝ} (D : SourceFiniteCurvatureProfile f g)
include D

theorem boundary_limit :
    Tendsto (boundary f g) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hf,hg⟩ := source_tip_quotients D
  have hi : 𝓝[>] (0:ℝ) ≤ 𝓝[Icc 0 1] 0 :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      (mem_nhdsGT_iff_exists_Ioc_subset.mpr ⟨1,mem_Ioi.mpr zero_lt_one,Ioc_subset_Icc_self⟩))
  have h : Tendsto (fun r => g r/r^2) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Real.norm_eq_abs,abs_div,abs_pow,sq_abs] using hg.mono_left hi
  unfold boundary
  simpa only [mul_div_assoc,mul_zero,add_zero] using h.add ((hf.mono_left hi).const_mul 2)

theorem nonnegative_remainder {a : ℝ} (ha : 0<a) :
    0 ≤ᶠ[ae (volume.restrict (Icc a 1))] remainder f g := by
  filter_upwards [ae_restrict_mem (s:=Icc a 1) measurableSet_Icc] with r hr
  exact div_nonneg (sq_nonneg _) (source_profile_positive D ⟨ha.trans_le hr.1,hr.2⟩).le

theorem remainder_bound (hs : g 1 = 4) {b : ℝ} (hb : 0<b) (hb' : b≤1) :
    (∫ r in Icc b 1, remainder f g r) + 144 ≤ curvatureAction f (deriv g) 1 := by
  have h : Tendsto (fun a => (∫ r in Icc b 1, remainder f g r) +
      24*(boundary f g 1-boundary f g a)) (𝓝[>] 0)
      (𝓝 ((∫ r in Icc b 1, remainder f g r)+144)) := by
    have e : boundary f g 1 = 6 := by rw [boundary,hs,D.profile_one];norm_num
    simpa only [sub_zero,e,show (24:ℝ)*6=144 by norm_num] using
      (((boundary_limit D).const_sub (boundary f g 1)).const_mul 24).const_add
        (∫ r in Icc b 1, remainder f g r)
  refine le_of_tendsto h ?_
  filter_upwards [mem_nhdsGT_iff_exists_Ioc_subset.mpr
    (show ∃ u ∈ Ioi (0:ℝ), Ioc 0 u ⊆ Ioc 0 b from ⟨b,hb,subset_rfl⟩)] with a ha
  obtain ⟨hi,he⟩ := square_completion D ha.1 (ha.2.trans hb')
  refine (add_le_add_right (setIntegral_mono_set (s:=Icc b 1) hi (nonnegative_remainder D ha.1)
    (Eventually.of_forall (fun _ h => Icc_subset_Icc ha.2 (le_refl (1:ℝ)) h))) _).trans ?_
  rw [←he,curvatureAction]
  refine setIntegral_mono_set D.action_integrable ?_
    (Eventually.of_forall (fun _ h => Icc_subset_Icc ha.1.le le_rfl h))
  filter_upwards [source_profile_positive_ae D] with x hx
  exact div_nonneg (sq_nonneg _) hx.le

theorem minimum_bound (hs : g 1 = 4) : 144 ≤ curvatureAction f (deriv g) 1 := by
  simpa using remainder_bound D hs zero_lt_one le_rfl

theorem equation_at_minimum (hs : g 1 = 4)
    (hE : curvatureAction f (deriv g) 1 = 144) {a : ℝ} (ha : 0<a) (hb : a≤1) :
    ∀ᵐ r ∂volume.restrict (Icc a 1), deriv g r = 12 * f r/r^2 := by
  have hi := (square_completion D ha hb).1
  have hp := nonnegative_remainder D ha
  have he : (∫ r in Icc a 1, remainder f g r) = 0 :=
    le_antisymm (by linarith [remainder_bound D hs ha hb]) (integral_nonneg_of_ae hp)
  have hz := (setIntegral_eq_zero_iff_of_nonneg_ae hp hi).mp he
  filter_upwards [hz,ae_restrict_mem measurableSet_Icc] with r hr h
  have h0 := source_profile_positive D ⟨ha.trans_le h.1,h.2⟩
  change remainder f g r = 0 at hr
  rw [remainder,div_eq_zero_iff] at hr
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hr.resolve_right h0.ne'))

end UV.WeightedRadialCurvatureSource
