import UV.MagneticRateState

/-! Operator trace of the preparation times the magnetic loss.
The limit is complex and the coefficient itself is real. The error
bound compares any two sufficiently short proper times. -/

noncomputable section
open Real Set Filter MeasureTheory UV.ContinueNormalHolonomy UV.QuarticTrace
open scoped Topology ENNReal InnerProductSpace
namespace UV.HorizontalField

set_option maxHeartbeats 1200000


open UV.ThermalPair.Duhamel (NuclearCost)
variable {J : Type*} {C : ℝ} {ρ : NOp}

theorem state_quadratic (d : RadialRate) (hρ : NuclearCost J ρ C)
    (hp : ρ.IsPositive) {t : ℝ} (ht : 0<t) :
    Tendsto (fun b : ℝ => (b^2)⁻¹ • tr (ρ*lossOp (physical d) b t)) (𝓝[≠] 0)
      (𝓝 ((scalarMagneticQuadratic * prepared (weight ρ) modes (normalModeHeat t) : ℝ):ℂ)) := by
  have h := ((pairOp hρ).continuous.tendsto _).comp (physical_quadratic d ht)
  have he (A : NOp) : pairOp hρ A=tr (ρ*A) := rfl
  simp only [Function.comp_def,(pairOp hρ).map_smul_of_tower,he,state_real_heat hp ht,
    Complex.real_smul] at h
  simpa only [Complex.real_smul,Complex.ofReal_mul] using h

theorem state_logarithm (hρ : NuclearCost J ρ C) (hp : ρ.IsPositive) (hn : ρ≠0)
    {T : ℝ} (hT : 0<T) :
    0 < (tr ρ).re ∧
    ¬ IntegrableOn (fun t => scalarMagneticQuadratic * prepared (weight ρ) modes
        (normalModeHeat t)/t) (Ioc 0 T) ∧
    ∀ η : ℝ,0<η → ∃ δ : ℝ,0<δ ∧ ∀ x y : ℝ,0<x → x≤y → y<δ →
      |(∫ t in Ioc x y,scalarMagneticQuadratic * prepared (weight ρ) modes
          (normalModeHeat t)/t) - scalarMagneticQuadratic * (tr ρ).re * log (y/x)| ≤
          η*log (y/x) := by
  letI := mode_countable
  have hs := weight_sum hρ
  have hx := weight_nonzero hp hn
  have hv := modes.orthonormal.norm_eq_one
  rw [state_trace hp,Complex.ofReal_re]
  refine ⟨?_,normalMode_divergence hs (weight_nn hp) hx hv hT,
    fun _ he => normalMode_log_estimate hs hv he⟩
  obtain ⟨i,hi⟩ := hx
  exact hi.trans_le (hs.le_tsum i (fun j _ => weight_nn hp j))

end UV.HorizontalField
