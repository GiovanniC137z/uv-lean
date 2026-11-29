import UV.ContinueWilsonFreeVacuum

/-! The zero-photon relative determinant is a limit of finite, explicitly
normalized spinor products. It has a finite strictly positive partition
over the common length preparation on the original Euclidean four-torus. -/

noncomputable section
open Real Finset Filter Set MeasureTheory
open scoped Topology
open UV.FurtherCurvatureShell (TorusMode)
namespace UV

def wilsonDetTwoMode (m w : ℝ) (k : TorusMode) (h : Fin 4 → ℝ) : ℝ :=
  let A := (wilsonPrincipal m w k:ℂ)⁻¹ • wilsonFreeHop w k h
  (1+A).det.re * exp (-A.trace.re)

theorem wilson_zero_photon_product_limit {m w : ℝ} (hm : 0<m) (hw : 0≤w)
    (h : Fin 4 → ℝ) (hh : ∀ j,1≤h j) :
    Tendsto (fun S : Finset TorusMode => exp (wilsonFirstWeight m w h (fun _ _ _ => 1)).re *
      ∏ k ∈ S,wilsonDetTwoMode m w k h) atTop (𝓝 (wilsonZeroPhotonWeight m w h)) := by
  obtain ⟨A,hA,hB⟩ := wilson_free_vacuum_summable hm hw
  have hs : Summable (fun k => wilsonFreeLogRemainder m w k h) := hA.of_norm_bounded (fun k => hB k h hh)
  have ht := continuous_exp.continuousAt.tendsto.comp hs.hasSum
  have he (k : TorusMode) : exp (wilsonFreeLogRemainder m w k h) = wilsonDetTwoMode m w k h := by
    dsimp only [wilsonFreeLogRemainder,wilsonDetTwoMode]
    rw [sub_eq_add_neg,exp_add,exp_log (wilson_free_relative_det_pos hm hw k h)]
  simp only [Function.comp_def,exp_sum,he] at ht
  simpa only [wilsonZeroPhotonWeight,exp_add] using ht.const_mul (exp (wilsonFirstWeight m w h (fun _ _ _ => 1)).re)

theorem wilson_zero_photon_aemeasurable {m w : ℝ} (hm : 0<m) (hw : 0≤w) (μ : Measure (Fin 4 → ℝ))
    (hh : ∀ᵐ h ∂μ, ∀ j,1≤h j) : AEMeasurable (wilsonZeroPhotonWeight m w) μ := by
  have hv (k : TorusMode) : Measurable (wilsonSineMomentum k) := by
    apply (PiLp.continuous_toLp 2 _).measurable.comp
    exact measurable_pi_lambda _ fun i => by fun_prop
  have hr (k : TorusMode) : Measurable (wilsonFreeLogRemainder m w k) := by
    simp_rw [funext (wilson_free_log_remainder_formula hm hw k)]
    unfold wilsonCosineMass
    fun_prop
  have hfirst : Measurable (fun h : Fin 4 → ℝ => (wilsonFirstWeight m w h (fun _ _ _ => 1)).re) := by
    unfold wilsonFirstWeight
    apply Complex.continuous_re.measurable.comp
    apply Finset.measurable_sum
    intro j _
    apply Measurable.mul _ measurable_const
    exact Complex.continuous_ofReal.measurable.comp ((measurable_const.mul
      (wilson_displaced_measurable.comp (measurable_pi_apply j))).div_const _)
  have hsum : AEMeasurable (fun h => ∑' k,wilsonFreeLogRemainder m w k h) μ := by
    obtain ⟨A,hA,hB⟩ := wilson_free_vacuum_summable hm hw
    apply aemeasurable_of_tendsto_metrizable_ae (atTop : Filter (Finset TorusMode))
      (f:=fun S h => ∑ k ∈ S,wilsonFreeLogRemainder m w k h)
    · exact fun S => (Finset.measurable_sum S (fun k _ => hr k)).aemeasurable
    · exact hh.mono fun h hl => (hA.of_norm_bounded (fun k => hB k h hl)).hasSum
  exact (hfirst.aemeasurable.add hsum).exp

theorem wilson_zero_photon_partition {m w : ℝ} (hm : 0<m) (hw : 0≤w) (μ : Measure (Fin 4 → ℝ))
    [IsProbabilityMeasure μ] (hh : ∀ᵐ h ∂μ, ∀ j, h j∈Icc (1:ℝ) 2) :
    Integrable (wilsonZeroPhotonWeight m w) μ ∧ 0<∫ h,wilsonZeroPhotonWeight m w h ∂μ := by
  obtain ⟨c,C,hc,h⟩ := wilson_free_vacuum_bounds hm hw
  have hi : Integrable (wilsonZeroPhotonWeight m w) μ := by
    apply (integrable_const (μ:=μ) C).mono' (wilson_zero_photon_aemeasurable hm hw μ (hh.mono fun l hl j => (hl j).1)).aestronglyMeasurable
    filter_upwards [hh] with l hl
    rw [Real.norm_of_nonneg (show 0≤wilsonZeroPhotonWeight m w l from (exp_pos _).le)]
    exact (h l hl).2
  refine ⟨hi,hc.trans_le ?_⟩
  have he := integral_mono_ae (integrable_const (μ:=μ) c) hi (hh.mono fun l hl => (h l hl).1)
  simpa using he

end UV
