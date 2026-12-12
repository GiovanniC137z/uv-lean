import UV.NeutralTipPreparedTilt

/-! Polynomial duration bounds for the stationary one-hop resolvent.
The exponential moment on a single slab of length T suffices. -/
noncomputable section
namespace UV.OpticalPairVolume
open UV.SeamResummed Real MeasureTheory

private theorem scaled_exp {T : ℝ} (hT : 0<T) (x A : ℝ) :
    exp (x/(1+T)) ≤ exp A + exp (-(T*A))*exp x := by
  have p : 0<1+T := by positivity
  rcases le_total (x/(1+T)) A with h|h
  · exact (exp_le_exp.mpr h).trans (le_add_of_nonneg_right (by positivity))
  · rw [←exp_add]
    apply le_add_of_nonneg_of_le (exp_nonneg _)
    apply exp_le_exp.mpr
    apply (div_le_iff₀ p).mpr
    linarith only [mul_le_mul_of_nonneg_left ((le_div_iff₀ p).mp h) hT.le]

/-- The k-th post-hop moment grows at most as (1+T)^k. This uses the
actual law at each T and does not require a choice of translated windows
or an independently specified half-line probability space. -/
theorem neutral_duration_gauss_moments {T : ℝ} (hT : 0<T) (C : ℝ) (k : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (radial : Ω → RadialHistory T) (mr : Measurable radial)
    (law : μ.map radial = neutralContinuousRadialLaw hT) (G : Ω → ℝ) (mg : Measurable G)
    (gn : ∀ᵐ ω ∂μ, 0 ≤ G ω) (dom : ∀ᵐ ω ∂μ, G ω ≤ coulombClock C (radial ω)) :
    Integrable (fun ω => G ω^k) μ ∧
      (∫ ω, G ω^k ∂μ) ≤
        (1+T)^k*(k.factorial:ℝ)*(exp (neutralFrequency^2+C+C^2/8)+1) := by
  letI := neutral_continuous_radial_probability hT
  let A := neutralFrequency^2+C+C^2/8
  let D := (1+T)^k*(k.factorial:ℝ)
  have dp : 0≤D := by unfold D; positivity
  let B := fun r : RadialHistory T => exp A + exp (-(T*A))*exp (coulombClock C r)
  have mi : Measurable B := measurable_const.add
    (measurable_const.mul (measurable_coulomb_clock hT.le C).exp)
  have i : Integrable (fun r => exp (coulombClock C r)) (neutralContinuousRadialLaw hT) := by
    simpa using neutral_prepared_coulomb_exponential hT C 1
  have bi : Integrable B (neutralContinuousRadialLaw hT) :=
    (integrable_const _).add (i.const_mul _)
  have cap : (∫ r,B r ∂neutralContinuousRadialLaw hT) ≤ exp A+1 := by
    unfold B
    rw [integral_add (integrable_const _) (i.const_mul _),integral_const,integral_const_mul]
    simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
    apply add_le_add le_rfl
    refine (mul_le_mul_of_nonneg_left (neutral_prepared_clock_bound hT C) (exp_nonneg _)).trans_eq ?_
    unfold A
    rw [←exp_add,neg_add_cancel,exp_zero]
  have pi : Integrable (fun ω => B (radial ω)) μ := by
    apply (integrable_map_measure mi.aestronglyMeasurable mr.aemeasurable).mp
    rwa [law]
  have gh := (neutral_prepared_gauss_moments hT C k μ radial mr law G mg gn dom).1
  refine ⟨gh,?_⟩
  have bd : ∀ᵐ ω ∂μ,G ω^k ≤ D*B (radial ω) := by
    filter_upwards [gn,dom] with ω hn hd
    have p : 0<1+T := by positivity
    have fact : (0:ℝ)<k.factorial := by positivity
    have e := (div_le_iff₀ fact).mp
      (pow_div_factorial_le_exp _ (div_nonneg hn p.le) k)
    rw [div_pow] at e
    have u := (div_le_iff₀ (pow_pos p k)).mp e
    have b : exp (G ω/(1+T)) ≤ B (radial ω) :=
      (exp_le_exp.mpr (div_le_div_of_nonneg_right hd p.le)).trans (scaled_exp hT _ A)
    refine u.trans ?_
    unfold D
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right b fact.le) (pow_pos p k).le).trans_eq ?_
    ring
  refine (integral_mono_ae gh (pi.const_mul D) bd).trans ?_
  rw [integral_const_mul,←integral_map mr.aemeasurable mi.aestronglyMeasurable,law]
  exact mul_le_mul_of_nonneg_left cap dp

end UV.OpticalPairVolume
