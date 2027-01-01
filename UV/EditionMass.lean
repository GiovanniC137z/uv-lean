import UV.MeasuredFinishVacuum
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Positive minimal species and the two factors of the rest spin correction. -/
noncomputable section
namespace UV.EditionMass
open MeasureTheory Set Real Metric Filter
open scoped ENNReal Topology

/-- Single-species zero-transfer trace, with the mass squared in the heat kernel. -/
theorem species_factor {t : ℝ} (ht : 0<t) (M e F₂ : ℝ) :
    Tendsto (fun X => (e^2*F₂/4)*(UV.LocalLaws.heatTrace t X/X)*
      exp (-(M^2*t))/t) (𝓝[>] 0)
      (𝓝 (e^2/(48*π^2)*F₂*exp (-(M^2*t))/t)) := by
  simpa using UV.MeasuredFinish.reference_maxwell (Measure.dirac 0) ht (M^2) e F₂

private theorem inv_infinite {ε : ℝ} (hε : 0 < ε) :
    (∫⁻ t in Ioo 0 ε, ENNReal.ofReal t⁻¹) = ∞ := by
  by_contra hn
  have hi : IntegrableOn (fun t : ℝ => t⁻¹) (Ioo 0 ε) := by
    refine ⟨measurable_id.inv.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    refine lt_of_eq_of_lt (lintegral_congr_ae ?_) (lt_top_iff_ne_top.mpr hn)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (Real.enorm_eq_ofReal_abs _).trans (by rw [abs_of_pos (inv_pos.mpr ht.1)])
  have hr : IntegrableOn (fun t : ℝ => t^(-1:ℝ)) (Ioo 0 ε) := by
    simpa only [Real.rpow_neg_one] using hi
  exact lt_irrefl _ ((intervalIntegral.integrableOn_Ioo_rpow_iff hε).mp hr)

/-- Every non-null set of charged species forces divergence. The positive
inner integral at ε itself supplies a uniform lower bound at smaller times,
so no local finiteness or finite-multiplicity assumption is needed. -/
theorem species_divergence (ν : Measure ℝ) {e : ℝ → ℝ} (he : Measurable e)
    (hc : 0 < ν (Function.support e)) {ε : ℝ} (hε : 0 < ε) :
    (∫⁻ t in Ioo 0 ε, ENNReal.ofReal t⁻¹ *
      ∫⁻ M, ENNReal.ofReal (|e M|^2 * exp (-(t*M^2))) ∂ν) = ∞ := by
  let g (t M : ℝ) := ENNReal.ofReal (|e M|^2 * exp (-(t*M^2)))
  have hp : 0 < ∫⁻ M, g ε M ∂ν := by
    apply (lintegral_pos_iff_support (by unfold g; fun_prop)).mpr
    apply hc.trans_le
    apply measure_mono
    intro M hM
    change e M ≠ 0 at hM
    exact (ENNReal.ofReal_pos.mpr (show 0 < |e M|^2 * exp (-(ε*M^2)) by positivity)).ne'
  refine top_unique ?_
  calc
    ∞ = (∫⁻ t in Ioo 0 ε, ENNReal.ofReal t⁻¹) * ∫⁻ M, g ε M ∂ν := by
      rw [inv_infinite hε, ENNReal.top_mul hp.ne']
    _ = ∫⁻ t in Ioo 0 ε, ENNReal.ofReal t⁻¹ * ∫⁻ M, g ε M ∂ν := by
      rw [lintegral_mul_const _ (by fun_prop)]
    _ ≤ _ := by
      refine setLIntegral_mono' measurableSet_Ioo fun t ht => mul_le_mul_of_nonneg_left ?_ (by positivity)
      apply lintegral_mono
      intro M
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right ht.2.le (sq_nonneg _))))
        (sq_nonneg _))

abbrev Carrier (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Integration of a two-coordinate observable against the projected
uniform displacement law, with axis indices 4 and j denoted i and j. -/
def mean {n : ℕ} (L : ℝ) (i j : Fin n) (f : ℝ → ℝ → ℝ) :=
  (volume.real (ball (0 : Carrier n) 1))⁻¹ *
    ∫ y in ball (0 : Carrier n) 1, f (L*y i) (L*y j)

def chord (M u : ℝ) := ∫ s in (0:ℝ)..1, exp ((1-2*s)*M*u)

def spinMark {n : ℕ} (L M : ℝ) (i j : Fin n) :=
  (L^3)⁻¹ * mean L i j (fun u _ => u * sinh (M*u)) *
    mean L i j (fun u w => w^2 * chord M u)

private theorem mean_pos {n : ℕ} {L : ℝ} {i j : Fin n} {f : ℝ → ℝ → ℝ}
    (h : Continuous (fun y : Carrier n => f (L*y i) (L*y j)))
    (hn : ∀ u w, 0 ≤ f u w)
    (hk : ∃ y : Carrier n, ‖y‖ < 1 ∧ 0 < f (L*y i) (L*y j)) :
    0 < mean L i j f := by
  have hv : 0 < volume.real (ball (0 : Carrier n) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  refine mul_pos (inv_pos.mpr hv) ?_
  have hi := (h.continuousOn.integrableOn_compact (μ := volume)
    (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  apply (setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall (fun _ => hn _ _)) hi).mpr
  apply IsOpen.measure_pos _ ((isOpen_ne_fun h continuous_const).inter isOpen_ball)
  obtain ⟨y,hy,hf⟩ := hk
  exact ⟨y,hf.ne',by simpa using hy⟩

/-- The two rest factors are separately positive for any projected axes
of the uniform normal ball, at every positive scale and mass. -/
theorem spinMark_pos {n : ℕ} {L M : ℝ} (hL : 0<L) (hM : 0<M) (i j : Fin n) :
    0 < spinMark L M i j := by
  have hc (u : ℝ) : 0 < chord M u :=
    intervalIntegral.integral_pos zero_lt_one (by fun_prop)
      (fun _ _ => (exp_pos _).le) ⟨0,left_mem_Icc.mpr zero_le_one,exp_pos _⟩
  have hcc : Continuous (chord M) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f:=fun u s => exp ((1-2*s)*M*u)) (by unfold Function.uncurry; fun_prop) 0 1
  have hy (k : Fin n) : ‖(EuclideanSpace.single k (1/2) : Carrier n)‖ < 1 := by
    rw [EuclideanSpace.norm_single,Real.norm_eq_abs]; norm_num
  refine mul_pos (mul_pos (by positivity) (mean_pos (by fun_prop) ?_ ?_))
    (mean_pos (by fun_prop) ?_ ?_)
  · intro u _
    rcases le_total 0 u with hu | hu
    · exact mul_nonneg hu (sinh_nonneg_iff.mpr (mul_nonneg hM.le hu))
    · exact mul_nonneg_of_nonpos_of_nonpos hu (sinh_nonpos_iff.mpr
        (mul_nonpos_of_nonneg_of_nonpos hM.le hu))
  · refine ⟨_,hy i,?_⟩
    simp only [EuclideanSpace.single_apply,ite_true]
    exact mul_pos (by positivity) (sinh_pos_iff.mpr (by positivity))
  · exact fun u w => mul_nonneg (sq_nonneg w) (hc u).le
  · refine ⟨_,hy j,?_⟩
    simp only [EuclideanSpace.single_apply,ite_true]
    exact mul_pos (by positivity) (hc _)
end UV.EditionMass
