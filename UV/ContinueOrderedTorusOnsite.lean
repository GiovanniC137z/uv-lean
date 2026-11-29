import UV.ContinueTwoBandFourierContraction

/-! The spatially local onsite inverse on every temporal fiber of the
position slab, with its signed causal carrier and real temporal Wilson
transport. The spatial variable is held fixed, including at zero hops. -/

noncomputable section
open MeasureTheory Real Set Filter
namespace UV.SectorPlane

structure OrderedOpenSlab where
  T : ℝ
  L₁ : ℝ
  L₂ : ℝ
  L₃ : ℝ
  periods : 0 < L₁ ∧ 0 < L₂ ∧ 0 < L₃
  m : ℝ
  mass : 0 < m
  σ : ℝ
  width : 0 < σ
  q : ℝ
  g : ℝ
  A : TwoBandPoint → Spatial →L[ℝ] ℝ
  φ : TwoBandPoint → ℝ
  spatial : Continuous A
  temporal : Continuous φ

def orderedOnsiteFiber (upper : Bool) {φ : TwoBandPoint → ℝ} (hφ : Continuous φ) {m : ℝ}
    (hm : 0 ≤ m) (q : ℝ) (x : Spatial) : SlabKernel.Bounded ℝ where
  val t s := twoBandSlabTemporalFactor upper φ m q (t,x) (s,x)
  measurable := (twoBand_slab_temporal_factor_measurable upper hφ m q).comp
    (show Measurable (fun p : ℝ × ℝ => ((p.1,x),(p.2,x))) from
      (measurable_fst.prodMk measurable_const).prodMk (measurable_snd.prodMk measurable_const))
  bound := 1
  nonneg := zero_le_one
  bounded t s := twoBand_slab_temporal_factor_norm upper φ hm q (t,x) (s,x)

def orderedCarrierLag (m : ℝ) : ℝ → ℝ := (Ici 0).indicator (fun u => exp (-m*u))

private theorem lag_mass {m : ℝ} (hm : 0 < m) :
    (∫ u, orderedCarrierLag m u) = 1/m := by
  rw [orderedCarrierLag,integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi]
  simpa using integral_exp_mul_Ioi (neg_lt_zero.mpr hm) 0

private theorem lag_section {m : ℝ} (hm : 0 < m) (slope : Bool) (t T : ℝ) :
    (∫ s in Icc (-T) T, orderedCarrierLag m (if slope then t-s else s-t)) ≤ 1/m := by
  let L (s : ℝ) := orderedCarrierLag m (if slope then t-s else s-t)
  have he : (∫ s, L s) = 1/m := by
    cases slope
    · exact (integral_sub_right_eq_self _ t).trans (lag_mass hm)
    · exact (integral_sub_left_eq_self _ volume t).trans (lag_mass hm)
  have hi : Integrable L := Integrable.of_integral_ne_zero (he.trans_ne (one_div_ne_zero hm.ne'))
  exact (integral_mono_measure Measure.restrict_le_self
    (ae_of_all _ (fun _ => Set.indicator_nonneg (fun _ _ => exp_nonneg _) _)) hi).trans_eq he

private theorem fiber_lag (u : Bool) {φ : TwoBandPoint → ℝ} (hφ : Continuous φ) {m : ℝ}
    (hm : 0 ≤ m) (q : ℝ) (x : Spatial) (t s : ℝ) :
    ‖(orderedOnsiteFiber u hφ hm q x).val t s‖ ≤ orderedCarrierLag m (if u then t-s else s-t) := by
  change ‖twoBandSlabTemporalFactor u φ m q (t,x) (s,x)‖ ≤ _
  rw [twoBandSlabTemporalFactor,norm_mul,twoBand_onsite_transport_unit,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
  change |if u then (if s ≤ t then (1:ℝ) else 0) else (if t < s then -1 else 0)| *
    exp (-m*|t-s|) ≤ _
  cases u <;> rcases lt_trichotomy t s with ht | rfl | ht <;>
    simp_all [orderedCarrierLag,Set.indicator,abs_of_nonneg,abs_of_neg,sub_nonneg,sub_neg,lt_asymm] <;>
    split_ifs <;> (try simp_all [abs_of_nonneg,sub_nonneg]) <;> first | positivity | linarith


theorem ordered_onsite_fiber_contraction (u : Bool) {φ : TwoBandPoint → ℝ} (hφ : Continuous φ)
    {m : ℝ} (hm : 0 < m) (q T : ℝ) (x : Spatial) :
    ‖SlabKernel.operator (volume.restrict (Icc (-T) T)) (orderedOnsiteFiber u hφ hm.le q x)‖ ≤ 1/m := by
  let K := orderedOnsiteFiber u hφ hm.le q x
  let ν := (volume : Measure ℝ).restrict (Icc (-T) T)
  let hbound (z : ℝ) (sg : Bool) (f : ℝ → ℝ) (hf : Measurable f) (hn : ∀ s, 0 ≤ f s)
      (h : ∀ s, f s ≤ orderedCarrierLag m (if sg then z-s else s-z)) :
      (∫ s, f s ∂ν) ≤ 1/m := by
    let L (s : ℝ) := orderedCarrierLag m (if sg then z-s else s-z)
    have he : (∫ s, L s) = 1/m := by
      cases sg
      · exact (integral_sub_right_eq_self _ z).trans (lag_mass hm)
      · exact (integral_sub_left_eq_self _ volume z).trans (lag_mass hm)
    have hL : Integrable L ν := (Integrable.of_integral_ne_zero (he.trans_ne (one_div_ne_zero hm.ne'))).integrableOn
    have hI := hL.mono' hf.aestronglyMeasurable (ae_of_all _ (fun s => by simpa only [Real.norm_of_nonneg (hn s)] using h s))
    exact (integral_mono hI hL h).trans (lag_section hm sg z T)
  apply SlabKernel.schur_test _ _ (by positivity)
  · intro t
    exact hbound t u _ (K.measurable.comp (measurable_const.prodMk measurable_id)).norm (fun _ => norm_nonneg _)
      (fun s => fiber_lag u hφ hm.le q x t s)
  · intro s
    apply hbound s (!u) _ (K.measurable.comp (measurable_id.prodMk measurable_const)).norm (fun _ => norm_nonneg _)
    intro t; cases u <;> exact fiber_lag _ hφ hm.le q x t s

end UV.SectorPlane
