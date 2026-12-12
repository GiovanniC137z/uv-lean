import UV.RigidFinishPolar
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Uniqueness and identification of the shifted charge law

The spectral measure is characterized by its heat matrix elements. Here
the equality of Laplace transforms is upgraded to equality of measures
by polynomial approximation after y ↦ exp(-y).
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real Polynomial Asymptotics
open scoped ENNReal RealInnerProductSpace Topology

namespace UV.RigidFinish

open UV.SectorPlane UV.ContinueRigidLaw UV.ContinueRigidThreshold

private abbrev Interval := Icc (0:ℝ) 1

private def embedEnergy (y : ℝ) : Interval :=
  ⟨exp (-(max y 0)), (exp_pos _).le, exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _))⟩

private theorem embed_meas : Measurable embedEnergy := by
  apply Measurable.subtype_mk
  exact (measurable_id.max measurable_const).neg.exp

private theorem embed_invert {μ : Measure ℝ} (h : ∀ᵐ x ∂μ, 0 ≤ x) :
    (μ.map embedEnergy).map (fun x : Interval => -log (x : ℝ)) = μ := by
  rw [Measure.map_map (measurable_subtype_coe.log.neg) embed_meas]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [h] with x hx
  simp [embedEnergy, max_eq_left hx]

private theorem moment_laplace {μ : Measure ℝ} (h : ∀ᵐ x ∂μ, 0 ≤ x) (k : ℕ) :
    (∫ y : Interval, (y : ℝ)^k ∂μ.map embedEnergy) = (laplaceTransform μ k).toReal := by
  rw [integral_map embed_meas.aemeasurable (measurable_subtype_coe.pow_const k).aestronglyMeasurable]
  rw [integral_eq_lintegral_of_nonneg_ae]
  · congr 1
    apply lintegral_congr_ae
    filter_upwards [h] with x hx
    simp [embedEnergy, max_eq_left hx, ← Real.exp_nat_mul, laplaceTest]
  · exact ae_of_all _ fun _ => pow_nonneg (exp_pos _).le _
  · exact ((measurable_subtype_coe.comp embed_meas).pow_const k).aestronglyMeasurable

private theorem integrable_polynomial (p : ℝ[X]) (μ : Measure Interval) [IsFiniteMeasure μ] :
    Integrable (fun x : Interval => p.eval (x : ℝ)) μ :=
  (p.continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem moment_ext {μ ν : Measure Interval}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ k : ℕ, (∫ x, (x : ℝ)^k ∂μ) = ∫ x, (x : ℝ)^k ∂ν) : μ = ν := by
  have hpoly (p : ℝ[X]) :
      (∫ x, p.eval (x : ℝ) ∂μ) = ∫ x, p.eval (x : ℝ) ∂ν := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [Polynomial.eval_add]
      rw [integral_add (integrable_polynomial p μ) (integrable_polynomial q μ),
        integral_add (integrable_polynomial p ν) (integrable_polynomial q ν), hp, hq]
    | monomial n a =>
      simp only [Polynomial.eval_monomial, integral_const_mul, h n]
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  by_contra hne
  let δ := |(∫ x, f x ∂μ) - ∫ x, f x ∂ν|
  have hp : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨p, hnear⟩ := exists_polynomial_near_continuousMap 0 1 f.toContinuousMap (δ/3)
    (by positivity)
  have bound (ρ : Measure Interval) [IsProbabilityMeasure ρ] :
      |(∫ x, p.eval (x : ℝ) ∂ρ) - ∫ x, f x ∂ρ| ≤ δ/3 := by
    rw [← integral_sub (integrable_polynomial p ρ) (f.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)), ← Real.norm_eq_abs]
    have hh : ∀ᵐ x : Interval ∂ρ, ‖p.eval (x : ℝ) - f x‖ ≤ δ/3 :=
      ae_of_all _ fun x => ((p.toContinuousMapOn _ - f.toContinuousMap).norm_coe_le_norm x).trans
        hnear.le
    simpa using norm_integral_le_of_norm_le_const hh
  have h₁ := bound μ
  rw [hpoly] at h₁
  have h₂ := bound ν
  have h₃ := abs_sub_le (∫ x, f x ∂μ) (∫ x, p.eval (x : ℝ) ∂ν) (∫ x, f x ∂ν)
  rw [abs_sub_comm (∫ x, f x ∂μ) (∫ x, p.eval (x : ℝ) ∂ν)] at h₃
  change δ ≤ _ at h₃
  linarith

theorem laplace_unique {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) (hν : ∀ᵐ x ∂ν, 0 ≤ x)
    (h : ∀ τ : ℝ, 0 ≤ τ → laplaceTransform μ τ = laplaceTransform ν τ) : μ = ν := by
  haveI := Measure.isProbabilityMeasure_map embed_meas.aemeasurable (μ := μ)
  haveI := Measure.isProbabilityMeasure_map embed_meas.aemeasurable (μ := ν)
  have he : μ.map embedEnergy = ν.map embedEnergy :=
    moment_ext fun k => by rw [moment_laplace hμ, moment_laplace hν, h _ (by positivity)]
  exact (embed_invert hμ).symm.trans (by rw [he, embed_invert hν])

theorem emitted_nonnegative (ν : Measure ℝ) [IsFiniteMeasure ν] {b₀ B : ℝ}
    (hb₀ : 0 < b₀) (hB : b₀ ≤ B) (hν : ∀ᵐ b ∂ν, b₀ ≤ b ∧ b ≤ B) :
    ∀ᵐ x ∂emittedEnergyLaw ν B, 0 ≤ x := by
  haveI := finite_residualMeasure ν hb₀ hB hν
  haveI := probability_compoundPoisson _ (residualMeasure_nonneg ν B)
  apply conv_nonneg _ (nonneg_compoundPoisson _ (residualMeasure_nonneg ν B))
  rw [ae_iff]
  simp only [not_le]
  change (gammaMeasure (ν.real univ) B) (Iio 0) = 0
  rw [gammaMeasure, withDensity_apply _ measurableSet_Iio]
  refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans (by simp)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Iio] with x hx
  exact gammaPDF_of_neg hx

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Domain invariance under scalar multiplication and homogeneity of the
unbounded Hamiltonian, without requiring any action outside that domain. -/
def Charged.Homogeneous {X : Type} [MeasurableSpace X] {μ : Measure X}
    {m : Modes μ} {b : ℝ} (A : Charged m b F) : Prop :=
  ∀ ψ ∈ A.domain, ∀ c : ℝ, c • ψ ∈ A.domain ∧ A.H (c • ψ) = c • A.H ψ

namespace Polarization

variable (P : Polarization) (e : ℝ) {a : ℝ} {v : Spatial}
  {ha : 0 < a} {hv : ‖v‖ < 1} {core : ℝ}
  {A : Charged (P.modes e ha hv) (core + e^2/(8*π^2*a)) F}

/-- Construct a strong heat orbit at the vacuum, instead of requiring
a semigroup convergence axiom for infrared-cutoff approximations. -/
def orbit (hH : A.Homogeneous) : Evolution A where
  state t := exp (-(exponent e a v t)) • A.E ((P.modes e ha hv).label t)
  start := by simp [exponent]
  cont := by
    have hc : ContinuousOn (exponent e a v) (Ici 0) :=
      fun _ ht => (P.exponent_deriv e ha hv ht).continuousAt.continuousWithinAt
    have he : Continuous A.E :=
      continuous_iff_continuousAt.mpr fun x => (A.derivative x).continuousAt
    exact (Real.continuous_exp.comp_continuousOn hc.neg).smul
      (he.comp_continuousOn (fun _ ht =>
        ((P.modes e ha hv).label_derivative ht).continuousWithinAt))
  dom := fun _ ht => (hH _ (A.action_label ht.le).1 _).1
  heat := by
    intro t ht
    let m := P.modes e ha hv
    have hd := (P.exponent_deriv e ha hv ht.le).neg.exp
    have he := (A.derivative (m.label t)).comp_hasDerivAt t
      ((m.label_derivative ht.le).hasDerivAt (Ici_mem_nhds ht))
    convert hd.smul he using 1
    rw [(hH _ (A.action_label ht.le).1 _).2, (A.action_label ht.le).2,
      (P.modes e ha hv).rate_eq ht.le]
    simp only [Pi.neg_apply, Function.comp_apply, m]
    module

/-- Spectral law of excess energy K₁ − E*. The definition refers only to
the heat orbit. It makes no assertion about continuity, atoms or density. -/
def IsLaw (T : Evolution A) (μ : Measure ℝ) : Prop :=
  (∀ᵐ x ∂μ, 0 ≤ x) ∧
    ∀ τ, 0 ≤ τ → laplaceTransform μ τ = ENNReal.ofReal ⟪T.state τ, A.E 0⟫

theorem law_probability {T : Evolution A} {μ : Measure ℝ} (h : IsLaw P e T μ) :
    IsProbabilityMeasure μ := by
  constructor
  simpa [laplaceTransform_zero, T.start, A.gram] using h.2 0 le_rfl

theorem law_unique {T : Evolution A} {μ ν : Measure ℝ}
    (hμ : IsLaw P e T μ) (hν : IsLaw P e T ν) : μ = ν := by
  haveI := P.law_probability e hμ
  haveI := P.law_probability e hν
  exact laplace_unique hμ.1 hν.1 fun τ hτ => (hμ.2 τ hτ).trans (hν.2 τ hτ).symm

theorem moving_law (T : Evolution A) (he : e ≠ 0) (hm : v ≠ 0) :
    IsLaw P e T (emittedEnergyLaw (dopplerRateMeasure (angularMeasure e v) a v)
      (2*a/(1-‖v‖))) := by
  haveI := finite_angularMeasure e hv
  have hlow : 0 < 2*a/(1+‖v‖) := by positivity
  have hhigh : 2*a/(1+‖v‖) ≤ 2*a/(1-‖v‖) :=
    div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hv) (by linarith [norm_nonneg v])
  haveI : IsFiniteMeasure (dopplerRateMeasure (angularMeasure e v) a v) :=
    Measure.isFiniteMeasure_map _ _
  exact ⟨emitted_nonnegative _ hlow hhigh (dopplerRate_bounds ha hv),
    fun _ ht => P.laplace_moving e T he hm ht⟩

theorem rest_law (T : Evolution A) (h : e = 0 ∨ v = 0) :
    IsLaw P e T (Measure.dirac 0) := by
  constructor
  · simp [ae_dirac_eq]
  · intro τ hτ
    rw [P.laplace_rest e T h hτ]
    simp [laplaceTransform, laplaceTest]

theorem unique_law (T : Evolution A) : ∃! μ, IsLaw P e T μ := by
  by_cases h : e = 0 ∨ v = 0
  · exact ⟨_, P.rest_law e T h, fun _ hm => P.law_unique e hm (P.rest_law e T h)⟩
  · push Not at h
    exact ⟨_, P.moving_law e T h.1 h.2,
      fun _ hm => P.law_unique e hm (P.moving_law e T h.1 h.2)⟩

/-- The edge statement for any vacuum spectral law of any strong heat
orbit solving the charged initial-value problem. -/
theorem charged_density {T : Evolution A} {μ : Measure ℝ} (h : IsLaw P e T μ)
    (he : e ≠ 0) (hm : v ≠ 0) :
    let α := ∫ n, angularWeight e v n ∂solidAngle
    let ν := dopplerRateMeasure (angularMeasure e v) a v
    let B := 2*a/(1-‖v‖)
    let C := (2*a)^α * exp (-(∫ n, angularWeight e v n * log (doppler v n) ∂solidAngle))
    let f := gammaPoissonDensity (residual ν B) α B
    0 < α ∧ μ ≪ volume ∧ μ = volume.withDensity f ∧
      (fun x ↦ (f x).toReal) ~[𝓝[>] (0 : ℝ)] fun x ↦ C/Gamma α * x^(α-1) := by
  intro α ν B C f
  have heq := P.law_unique e h (P.moving_law e T he hm)
  have hd := movingCharge_density_edge e ha hv he hm
  dsimp only at hd
  rw [heq]
  refine ⟨angularWeight_integral_pos e hv he hm, ?_, hd⟩
  rw [hd.1]
  exact withDensity_absolutelyContinuous _ _

theorem charged_atom {T : Evolution A} {μ : Measure ℝ} (h : IsLaw P e T μ)
    (h₀ : e = 0 ∨ v = 0) : μ = Measure.dirac 0 :=
  P.law_unique e h (P.rest_law e T h₀)

end Polarization
end UV.RigidFinish
