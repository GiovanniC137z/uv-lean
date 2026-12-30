import UV.ZeroBoxUniformSelection

/-! Finite products of polarization components at possibly repeated external readings. Individual surjectivity suffices. Independence of the readings is unnecessary. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.BoxLimit.Uniform

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.CommonSink UV.SectorPlane.CTPacketGraph
local notation "V" => OSFourSpace

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasureSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
    [(volume : Measure X).IsAddHaarMeasure]
    {I : Type} [Fintype I] {b : I → Pol} (P : ∀ i,Selection (b i))
    (A : I → X →ₗ[ℝ] Spatial) (k : I → Fin 3)

def weight (x : X) : ℂ := ∏ i, (((P i).get (A i x)).val (k i) : ℂ)

omit [(volume : Measure X).IsAddHaarMeasure] in
theorem weight_measurable : Measurable (weight P A k) := by
  apply Finset.measurable_prod
  intro i _
  have h := ((P i).measurable.comp (A i).continuous_of_finiteDimensional.measurable).subtype_val
  exact Complex.continuous_ofReal.measurable.comp ((PiLp.continuous_apply 2 _ (k i)).measurable.comp h)

omit [MeasureSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
    [(volume : Measure X).IsAddHaarMeasure] in
theorem weight_le (x : X) : ‖weight P A k x‖ ≤ 1 := by
  rw [weight,norm_prod]
  apply Finset.prod_le_one (fun _ _ => norm_nonneg _)
  intro i _
  rw [Complex.norm_real]
  exact (PiLp.norm_apply_le _ _).trans ((P i).unit _).le

theorem weight_ae (ha : ∀ i,Function.Surjective (A i)) :
    ∀ᵐ x : X, ContinuousAt (weight P A k) x ∧
      weight P A k x = weight (fun i => standard (b i)) A k x := by
  have h := ae_all_iff.mpr (fun i => (P i).regular (ha i))
  filter_upwards [h] with x hx
  constructor
  · unfold ContinuousAt weight
    apply tendsto_finset_prod
    intro i _
    have h : Continuous (fun u : Pol => (u.val (k i) : ℂ)) :=
      Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ (k i)).comp continuous_subtype_val)
    exact h.continuousAt.tendsto.comp (hx i).1.tendsto
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [(hx i).2]
  rfl

end UV.BoxLimit.Uniform
