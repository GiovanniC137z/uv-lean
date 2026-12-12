import UV.ContinueSeamHardyLimit

/-! A finite reference measure for the actual continuous radial preparation.
The reference law below is defined by undoing the potential weight. Only
its normalization and its relation to the prepared law are needed here. -/

noncomputable section
namespace UV.OpticalPairVolume
open UV.SeamAngular UV.SeamResummed
open Real MeasureTheory Set Filter
open scoped ENNReal Topology

private theorem inverse_weight {T : ℝ} (hT : 0<T) :
    Integrable (fun r => exp (2*inverseSquareClock r)) (neutralContinuousRadialLaw hT) := by
  simpa only [div_eq_mul_inv (2:ℝ),intervalIntegral.integral_const_mul,inverseSquareClock] using
    seam_neutral_hardy_exponential hT

/-- Removing the neutral conjugation weight at its full coupling is integrable. -/
def neutralReferenceLaw {T : ℝ} (hT : 0<T) :=
  (neutralContinuousRadialLaw hT).tilted (fun r => 2*inverseSquareClock r)

theorem neutral_reference_probability {T : ℝ} (hT : 0<T) :
    IsProbabilityMeasure (neutralReferenceLaw hT) := by
  letI := neutral_continuous_radial_probability hT
  exact isProbabilityMeasure_tilted (f:=fun r => 2*inverseSquareClock r) (inverse_weight hT)

theorem neutral_reference_wall {T : ℝ} (hT : 0<T) :
    ∀ᵐ r ∂neutralReferenceLaw hT, ∀ t∈Icc 0 T,r.val t≤1 :=
  (tilted_absolutelyContinuous _ _).ae_le (neutral_continuous_radial_wall hT)

/-- Retilting with the potential 2/r² recovers the constructed path
law itself, hence preserves all correlations and all marked observations. -/
theorem neutral_reference_retilt {T : ℝ} (hT : 0<T) :
    neutralRadialLaw (neutralReferenceLaw hT) = neutralContinuousRadialLaw hT := by
  letI := neutral_continuous_radial_probability hT
  have e : (fun r : RadialHistory T => -2*inverseSquareClock r) =
      -(fun r => 2*inverseSquareClock r) := by ext; simp
  rw [neutralRadialLaw,e]
  exact tilted_neg_same (f:=fun r => 2*inverseSquareClock r) (inverse_weight hT)

/-- The inverse-radius clock has all exponential moments on the actual
positive continuous slab, with arbitrary real coefficients. -/
theorem neutral_prepared_coulomb_exponential {T : ℝ} (hT : 0<T) (C b : ℝ) :
    Integrable (fun r => exp (b*coulombClock C r)) (neutralContinuousRadialLaw hT) := by
  letI := neutral_reference_probability hT
  rw [←neutral_reference_retilt hT]
  exact neutral_coulomb_exponential hT.le _ _ _

/-- Quantitative bound under the true stationary radial law. No
constant depending on a grid resolution or a cutoff remains. -/
theorem neutral_prepared_clock_bound {T : ℝ} (hT : 0<T) (C : ℝ) :
    (∫ r,exp (coulombClock C r) ∂neutralContinuousRadialLaw hT) ≤
      exp (T*(neutralFrequency^2+C+C^2/8)) := by
  let L := C+C^2/8
  let μ := neutralContinuousRadialLaw hT
  let F := fun r : RadialHistory T => exp (∫ t in (0:ℝ)..T,2/(r.val t)^2)
  have b : (∫ r,F r ∂μ) ≤ exp (T*neutralFrequency^2) := by
    apply (ENNReal.ofReal_le_ofReal_iff (exp_nonneg _)).mp
    rw [ofReal_integral_eq_lintegral_ofReal (seam_neutral_hardy_exponential hT)
      (.of_forall fun _ => exp_nonneg _)]
    exact seam_neutral_hardy_bound hT
  have i : Integrable (fun r => exp (coulombClock C r)) μ := by
    simpa using neutral_prepared_coulomb_exponential hT C 1
  have j : Integrable F μ := seam_neutral_hardy_exponential hT
  have point (r : RadialHistory T) : exp (coulombClock C r) ≤ exp (T*L)*F r := by
    unfold F
    rw [←exp_add]
    apply exp_le_exp.mpr
    have cp : ContinuousOn (fun t => C*(1+(r.val t)⁻¹)) (Icc 0 T) :=
      continuousOn_const.mul (continuousOn_const.add
        (r.val.continuous.continuousOn.inv₀ fun t ht => (r.property t ht).ne'))
    have cj : ContinuousOn (fun t => 2/(r.val t)^2) (Icc 0 T) :=
      continuousOn_const.div (r.val.continuous.pow _).continuousOn fun t ht => (pow_pos (r.property t ht) 2).ne'
    have ci := cj.intervalIntegrable_of_Icc hT.le (μ:=volume)
    have cl := intervalIntegrable_const (c:=L) (a:=0) (b:=T) (μ:=volume)
    have H := intervalIntegral.integral_mono_on hT.le (cp.intervalIntegrable_of_Icc hT.le)
      (cl.add ci) (fun t _ => by
        rw [div_eq_mul_inv,←inv_pow]
        dsimp [L]
        nlinarith [sq_nonneg ((r.val t)⁻¹-C/4)])
    simpa only [coulombClock,intervalIntegral.integral_add cl ci,intervalIntegral.integral_const,
      sub_zero,smul_eq_mul] using H
  refine (integral_mono i (j.const_mul _) point).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left b (exp_nonneg _)).trans_eq ?_
  rw [←exp_add]
  unfold L
  congr 1
  ring

/-- The same explicit moment budget applies to dependent post-hop
energies, provided only the radial marginal and the pathwise majorant. -/
theorem neutral_prepared_gauss_moments {T : ℝ} (hT : 0<T) (C : ℝ) (k : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (radial : Ω → RadialHistory T) (mr : Measurable radial)
    (law : μ.map radial = neutralContinuousRadialLaw hT) (G : Ω → ℝ) (mg : Measurable G)
    (gn : ∀ᵐ ω ∂μ, 0 ≤ G ω) (dom : ∀ᵐ ω ∂μ, G ω ≤ coulombClock C (radial ω)) :
    Integrable (fun ω => G ω^k) μ ∧
      (∫ ω, G ω^k ∂μ) ≤ (k.factorial:ℝ)*exp (T*(neutralFrequency^2+C+C^2/8)) := by
  letI := neutral_reference_probability hT
  rw [←neutral_reference_retilt hT] at law
  obtain ⟨i,b⟩ := uniform_gauss_moments hT.le _ C k μ radial mr law G mg gn dom
  rw [neutral_reference_retilt] at b
  exact ⟨i,b.trans (mul_le_mul_of_nonneg_left (neutral_prepared_clock_bound hT C) (by positivity))⟩

end UV.OpticalPairVolume
