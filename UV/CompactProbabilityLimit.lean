import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Compactness.Compact

/-! A compactness construction for probability laws. A common ultrafilter limit
of all continuous-test integrals defines a positive linear functional, and the
Riesz theorem produces its probability measure. No weak-limit existence is
assumed. -/

noncomputable section
open MeasureTheory Set Filter CompactlySupported CompactlySupportedContinuousMap
open scoped Topology
namespace UV

theorem compact_probability_limit {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : ℕ → Measure X) [∀ n, IsProbabilityMeasure (μ n)] :
    ∃ (ν : Measure X) (l : Filter ℕ), IsProbabilityMeasure ν ∧ l.NeBot ∧ l ≤ atTop ∧
      ∀ f : C(X, ℝ), Tendsto (fun n => ∫ x, f x ∂μ n) l (𝓝 (∫ x, f x ∂ν)) := by
  let K := (f : C_c(X, ℝ)) → Icc (-‖f.toContinuousMap‖) ‖f.toContinuousMap‖
  have hi (n : ℕ) (f : C_c(X, ℝ)) : Integrable f (μ n) :=
    f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have hb (n : ℕ) (f : C_c(X, ℝ)) :
      (∫ x, f x ∂μ n) ∈ Icc (-‖f.toContinuousMap‖) ‖f.toContinuousMap‖ := by
    apply abs_le.mp
    have h := norm_integral_le_of_norm_le_const
      (μ := μ n) (f := (f : X → ℝ)) (C := ‖f.toContinuousMap‖)
      (Eventually.of_forall (fun x => f.toContinuousMap.norm_coe_le_norm x))
    simpa only [Real.norm_eq_abs, Measure.real, measure_univ, ENNReal.toReal_one, mul_one] using h
  let F : ℕ → K := fun n f => ⟨∫ x, f x ∂μ n, hb n f⟩
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let L : K := (U.map F).lim
  have hF : Tendsto F (U : Filter ℕ) (𝓝 L) := (U.map F).le_nhds_lim
  have ht (f : C_c(X, ℝ)) :
      Tendsto (fun n => ∫ x, f x ∂μ n) (U : Filter ℕ) (𝓝 (L f).val) := by
    exact (continuous_subtype_val.tendsto _).comp ((continuous_apply f).tendsto _ |>.comp hF)
  let Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun f => (L f).val
      map_add' := by
        intro f g
        apply tendsto_nhds_unique (ht (f + g))
        simpa only [CompactlySupportedContinuousMap.coe_add, Pi.add_apply,
          integral_add (hi _ f) (hi _ g)] using (ht f).add (ht g)
      map_smul' := by
        intro c f
        apply tendsto_nhds_unique (ht (c • f))
        simpa only [CompactlySupportedContinuousMap.coe_smul, Pi.smul_apply,
          smul_eq_mul, integral_const_mul, RingHom.id_apply] using (ht f).const_mul c
      monotone' := by
        intro f g hfg
        apply le_of_tendsto_of_tendsto (ht f) (ht g)
        exact Eventually.of_forall (fun n => integral_mono (hi n f) (hi n g) hfg) }
  let oneC : C_c(X, ℝ) := ContinuousMap.liftCompactlySupported (ContinuousMap.const X 1)
  have hΛone : Λ oneC = 1 := by
    apply tendsto_nhds_unique (ht oneC)
    change Tendsto (fun n => ∫ _x : X, (1 : ℝ) ∂μ n) (U : Filter ℕ) (𝓝 1)
    simpa only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
      using (tendsto_const_nhds : Tendsto (fun _n : ℕ => (1 : ℝ)) (U : Filter ℕ) (𝓝 1))
  let ν := RealRMK.rieszMeasure Λ
  have hν : IsProbabilityMeasure ν := by
    constructor
    apply le_antisymm
    · have h := RealRMK.rieszMeasure_le_of_eq_one Λ (f := oneC)
        (fun _x => by simp [oneC]) isCompact_univ (fun _x _hx => by simp [oneC])
      simpa only [hΛone, ENNReal.ofReal_one] using h
    · have h := RealRMK.le_rieszMeasure_tsupport_subset Λ (f := oneC)
        (fun _x => by simp [oneC]) (V := univ) (subset_univ _)
      simpa only [hΛone, ENNReal.ofReal_one] using h
  refine ⟨ν, (U : Filter ℕ), hν, inferInstance, Ultrafilter.of_le _, ?_⟩
  intro f
  have h := ht (ContinuousMap.liftCompactlySupported f)
  have he := RealRMK.integral_rieszMeasure Λ (ContinuousMap.liftCompactlySupported f)
  change (∫ x, f x ∂ν) = (L (ContinuousMap.liftCompactlySupported f)).val at he
  rwa [← he] at h

end UV
