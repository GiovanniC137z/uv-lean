import UV.MagneticRatePlaneRoot
import UV.MagneticRatePlaneUniform
import UV.MagneticRateResponse

/-! The uncollapsed two-plane magnetic heat integral. The estimate is on the full normal Hilbert space, before any trace. The state need not commute with the normal Hamiltonian. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.HorizontalField.Cartesian

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.ExpandedRadialOperator UV.ContinueNormalHolonomy UV.QuarticTrace Real

open UV.ThermalPair.Duhamel (NuclearCost)
variable (d : RadialRate)

theorem all_fields :
    ∃ C : ℝ, 0 < C ∧ ∀ (x b t : ℝ), 0 < t →
      ‖root d x b t - b^2 • ((1/(6*(4*π)^2) : ℝ) • normalModeHeat t)‖ ≤ b^4*t^2*C := by
  obtain ⟨C,hC,h⟩ := uniform_bound (physical d)
  refine ⟨C,hC,fun x b t ht => ?_⟩
  rw [root_eq d x ht]
  exact h b t ht

theorem preparations {J : Type*} {C : ℝ} {ρ : NOp} (hρ : NuclearCost J ρ C)
    (hp : ρ.IsPositive) (hn : ρ ≠ 0) {T : ℝ} (hT : 0 < T) :
    (∀ x t : ℝ, 0 < t → Tendsto (fun b : ℝ => (b^2)⁻¹ • tr (ρ * root d x b t)) (𝓝[≠] 0)
      (𝓝 ((scalarMagneticQuadratic * prepared (HorizontalField.weight ρ) modes
        (normalModeHeat t) : ℝ) : ℂ))) ∧
    0 < (tr ρ).re ∧
    ¬ IntegrableOn (fun t => scalarMagneticQuadratic *
        prepared (HorizontalField.weight ρ) modes (normalModeHeat t)/t) (Ioc 0 T) ∧
    ∀ η : ℝ,0<η → ∃ δ : ℝ,0<δ ∧ ∀ v w : ℝ,0<v → v≤w → w<δ →
      |(∫ t in Ioc v w,scalarMagneticQuadratic *
        prepared (HorizontalField.weight ρ) modes (normalModeHeat t)/t) -
          scalarMagneticQuadratic * (tr ρ).re * log (w/v)| ≤ η * log (w/v) := by
  refine ⟨fun x t ht => ?_,state_logarithm hρ hp hn hT⟩
  simp_rw [root_eq d x ht]
  exact state_quadratic d hρ hp ht

theorem unweighted (x b : ℝ) :
    (∀ t : ℝ, 0 < t → Summable (fun i => ‖entry (root d x b t) i‖)) ∧
    Tendsto (fun t => t • tr (root d x b t)) (𝓝[>] 0)
      (𝓝 ((b^2/(60*(4*π)^2):ℝ):ℂ)) ∧
    (∀ t : ℝ, 0 < t → ∀ᶠ a : ℝ in 𝓝 0,
      HasSum (fun k => a^(k+2) • traceCoefficient (physical d) k t) (tr (root d x a t))) ∧
    (∀ t : ℝ, 0 < t → ∀ k : ℕ, Odd k → traceCoefficient (physical d) k t = 0) ∧
    (∀ k : ℕ,2 ≤ k → IntegrableOn (fun t => t⁻¹ • traceCoefficient (physical d) k t) (Ioo 0 1)) := by
  obtain ⟨hs,hl⟩ := physical_trace d b
  refine ⟨?_,?_,?_,fun _ ht => (physical_coefficients d ht).2.1,
    (physical_coefficients d zero_lt_one).2.2⟩
  · intro t ht
    rw [root_eq d x ht]
    exact hs t ht
  · apply hl.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [root_eq d x (show 0 < t from ht)]
  intro t ht
  simp_rw [root_eq d x ht]
  exact (physical_coefficients d ht).1

end UV.HorizontalField.Cartesian
