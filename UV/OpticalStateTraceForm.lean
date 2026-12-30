import UV.OpticalStateTraceKernel

/-! Riesz representation of the bounded endpoint form and identification of the actual sum over the incoming preparation. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.OpticalMoment.StateTrace

set_option maxHeartbeats 1500000

open UV.WilsonForm.AngularVacuum UV.ThermalPair.Duhamel UV.OpticalMoment.Model
open scoped ComplexInnerProductSpace

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {F : State → State → Z → ℂ}

namespace Ends
variable (A : Ends μ F)

def form (A : Ends μ F) : State →ₗ⋆[ℂ] State →ₗ[ℂ] ℂ where
  toFun v :=
    { toFun := value μ F v
      map_add' := A.right_add v
      map_smul' := fun a w => A.right_scale a v w }
  map_add' v w := LinearMap.ext (A.left_add v w)
  map_smul' a v := LinearMap.ext (A.left_scale a v)

include A in
theorem operator {D : ℝ}
    (h : ∀ v w, (∫ z, ‖F v w z‖ ∂μ) ≤ ‖v‖ * (D*‖w‖)) :
    ∃ B : State →L[ℂ] State, ∀ v w, ⟪B v,w⟫_ℂ = value μ F v w := by
  have hb (v w : State) : ‖A.form v w‖ ≤ D*‖v‖*‖w‖ :=
    (norm_integral_le_integral_norm _).trans ((h v w).trans_eq (by ring))
  exact ⟨InnerProductSpace.continuousLinearMapOfBilin (A.form.mkContinuous₂ D hb),
    InnerProductSpace.continuousLinearMapOfBilin_apply _⟩

theorem fold_eq [SFinite μ] (d : Preparation)
    (h : Integrable (d.folded F) (Measure.count.prod μ)) :
    (∫ z,d.folded F z ∂Measure.count.prod μ) = ∑' i,value μ F (d.v i) (d.v i) := by
  rw [integral_prod _ h,integral_countable' h.integral_prod_left]
  simp only [count_real_singleton,one_smul,Preparation.folded,value]

include A in
theorem independent [SFinite μ] {D : ℝ}
    (h : ∀ v w, (∫ z, ‖F v w z‖ ∂μ) ≤ ‖v‖ * (D*‖w‖))
    (d e : Preparation) {ρ : State →L[ℂ] State}
    (rd : Represents d.v ρ) (re : Represents e.v ρ)
    (hd : Integrable (d.folded F) (Measure.count.prod μ))
    (he : Integrable (e.folded F) (Measure.count.prod μ)) :
    (∫ z,d.folded F z ∂Measure.count.prod μ) = ∫ z,e.folded F z ∂Measure.count.prod μ := by
  obtain ⟨B,hB⟩ := A.operator h
  rw [fold_eq d hd,fold_eq e he]
  simpa only [hB] using same_read B d.trace e.trace rd re

end Ends

end UV.OpticalMoment.StateTrace
