import UV.ContinueSeamSelectionWilson
import UV.NeutralTipContinuousCharge

/-! The actual post-hop Coulomb clock at a moving charged depth. Its
arbitrary moments follow from one-time stationarity of the same
charged ground-state path, without independence of times. -/

noncomputable section

namespace UV.SeamAngular

open Real MeasureTheory Set Filter UV.CollarEigenmode UV.MovingChargedDepth
open UV.OpticalPairVolume UV.SeamResummed
open scoped ENNReal

private theorem seam_clock_density_moment {u : ℝ → ℝ}
    (hmom : ∀ n : ℝ, 0 ≤ n → Integrable (fun r => r ^ (-n)) (radialLaw u))
    (C : ℝ) (n : ℕ) : Integrable (fun r => (C * (1 + r⁻¹)) ^ n) (radialLaw u) := by
  apply ((hmom (n : ℝ) (Nat.cast_nonneg _)).const_mul ((2 * |C|) ^ n)).mono'
    (by fun_prop : Measurable (fun r : ℝ => (C * (1 + r⁻¹)) ^ n)).aestronglyMeasurable
  have hs : ∀ᵐ r ∂radialLaw u, r ∈ Ioc (0 : ℝ) 1 :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hs] with r hr
  have hinv : 1 ≤ r⁻¹ := (one_le_inv₀ hr.1).2 hr.2
  rw [norm_pow, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 + r⁻¹)]
  calc
    _ ≤ ((2 * |C|) * r⁻¹) ^ n := pow_le_pow_left₀ (by positivity) (by nlinarith [mul_nonneg (abs_nonneg C) (sub_nonneg.mpr hinv)]) _
    _ = _ := by rw [mul_pow, ← Real.rpow_neg_one, ← Real.rpow_natCast (r ^ (-1 : ℝ)) n,
      ← Real.rpow_mul hr.1.le, neg_one_mul]

private theorem seam_stationary_clock_even {T : ℝ} (hT : 0 < T)
    (P : Measure (RadialHistory T)) [IsProbabilityMeasure P] (u : ℝ → ℝ)
    (hstat : ∀ t ∈ Icc (0 : ℝ) T, P.map (fun r => r.val t) = radialLaw u)
    (hmom : ∀ n : ℝ, 0 ≤ n → Integrable (fun r => r ^ (-n)) (radialLaw u))
    (C : ℝ) (n : ℕ) (hn : Even n) : Integrable (fun r => coulombClock C r ^ n) P := by
  let τ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) T)
  let f (r : ℝ) := C * (1 + r⁻¹)
  have mf : Measurable f := by unfold f; fun_prop
  letI : IsFiniteMeasure τ := ⟨by simp [τ]⟩
  let F (a : ℝ × RadialHistory T) := (f (a.2.val a.1)) ^ n
  have ev : Continuous (fun a : ℝ × RadialHistory T => a.2.val a.1) :=
    continuous_eval.comp ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)
  have mF : Measurable F := (mf.comp ev.measurable).pow_const n
  have me (s : ℝ) : Measurable (fun r : RadialHistory T => r.val s) :=
    ((continuous_eval_const _).comp continuous_subtype_val).measurable
  have hI := seam_clock_density_moment hmom C n
  have joint : Integrable F (τ.prod P) := by
    apply (integrable_prod_iff mF.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) T) measurableSet_Ioc] with s hs
      apply (integrable_map_measure (mf.pow_const n).aestronglyMeasurable (me s).aemeasurable).mp
      rw [hstat s ⟨hs.1.le, hs.2⟩]
      exact hI
    · have e : (fun s : ℝ => ∫ r, ‖F (s,r)‖ ∂P) =ᵐ[τ]
          (fun _ => ∫ r, ‖f r ^ n‖ ∂radialLaw u) := by
        filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) T) measurableSet_Ioc] with s hs
        rw [← hstat s ⟨hs.1.le, hs.2⟩, integral_map (me s).aemeasurable (mf.pow_const n).norm.aestronglyMeasurable]
      exact (integrable_const _).congr e.symm
  apply (joint.integral_prod_right.const_mul (T ^ n * T⁻¹)).mono'
    ((measurable_coulomb_clock hT.le C).pow_const n).aestronglyMeasurable
  refine Eventually.of_forall fun r => ?_
  change ‖coulombClock C r ^ n‖ ≤ (T ^ n * T⁻¹) * (∫ s, f (r.val s) ^ n ∂τ)
  rw [Real.norm_of_nonneg (hn.pow_nonneg _), coulombClock, intervalIntegral.integral_of_le hT.le]
  have cf : ContinuousOn (fun s => f (r.val s)) (Icc 0 T) :=
    continuousOn_const.mul (continuousOn_const.add (r.val.continuous.continuousOn.inv₀
      (fun t ht => (r.property t ht).ne')))
  have cap := hn.convexOn_pow (𝕜 := ℝ) |>.map_set_average_le
    (continuous_id.pow n).continuousOn isClosed_univ
    (s := Set.univ) (μ := volume) (t := Ioc 0 T) (f := fun s => f (r.val s))
    (by simp [Real.volume_Ioc,hT]) (by simp [Real.volume_Ioc])
    (.of_forall fun _ => mem_univ _) (cf.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((cf.pow n).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  simp only [setAverage_eq, volume_real_Ioc_of_le hT.le, sub_zero, smul_eq_mul, mul_pow] at cap
  change (T⁻¹)^n * (∫ s, f (r.val s) ∂τ)^n ≤ T⁻¹ * ∫ s, f (r.val s)^n ∂τ at cap
  have H := mul_le_mul_of_nonneg_left cap (pow_nonneg hT.le n)
  rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hT.ne', one_pow, one_mul, ← mul_assoc] at H

/-- Every positive integer Coulomb-clock moment of the stationary charged
history is finite as soon as its common radial law is that of the lowest
charged pair. -/
theorem seam_stationary_clock_moments {T : ℝ} (hT : 0 < T)
    (P : Measure (RadialHistory T)) [IsProbabilityMeasure P] (u : ℝ → ℝ)
    (hstat : ∀ t ∈ Icc (0 : ℝ) T, P.map (fun r => r.val t) = radialLaw u)
    (hmom : ∀ n : ℝ, 0 ≤ n → Integrable (fun r => r ^ (-n)) (radialLaw u))
    (C : ℝ) (n : ℕ) : Integrable (fun r => coulombClock C r ^ n) P := by
  have hEven : Even (2 * n) := ⟨n, by ring⟩
  have hi := seam_stationary_clock_even hT P u hstat hmom C (2 * n) hEven
  apply ((integrable_const (1 : ℝ)).add hi).mono' ((measurable_coulomb_clock hT.le C).pow_const n).aestronglyMeasurable
  refine Eventually.of_forall fun r => ?_
  let x := coulombClock C r
  have he : |x| ^ (2 * n) = x ^ (2 * n) := by rw [← abs_pow, abs_of_nonneg (hEven.pow_nonneg _)]
  change ‖x ^ n‖ ≤ 1 + x ^ (2 * n)
  rw [norm_pow, Real.norm_eq_abs, ← he]
  by_cases h : |x| ≤ 1
  · linarith [pow_le_one₀ (abs_nonneg x) h (n := n), pow_nonneg (abs_nonneg x) (2*n)]
  · linarith only [pow_le_pow_right₀ (le_of_not_ge h) (show n ≤ 2*n by omega)]

end UV.SeamAngular
