import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The finite real normal constraint is the distributional pullback
of the product point mass under z ↦ D z + b, with b the boundary forcing.
We derive the Jacobian with Lebesgue measure before applying it to deltas. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace UV.NormalConstraint
variable {ι : Type*} [Fintype ι]
abbrev Modes (ι : Type*) := ι → ℝ

def jac (D : Modes ι ≃L[ℝ] Modes ι) : ℝ := |LinearMap.det D.toLinearEquiv.toLinearMap|

omit [Fintype ι] in
theorem jac_pos (D : Modes ι ≃L[ℝ] Modes ι) : 0 < jac D :=
  abs_pos.mpr D.toLinearEquiv.isUnit_det'.ne_zero

theorem affine_volume (D : Modes ι ≃L[ℝ] Modes ι) (b : Modes ι) :
    Measure.map (fun z => D z + b) volume =
      (ENNReal.ofReal (jac D))⁻¹ • (volume : Measure (Modes ι)) := by
  have hm : Measure.map D volume =
      ENNReal.ofReal |(LinearMap.det D.toLinearEquiv.toLinearMap)⁻¹| • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume D.toLinearEquiv.isUnit_det'.ne_zero
  rw [show (fun z => D z + b) = (fun z => z + b) ∘ D from rfl,
    ← Measure.map_map (show Measurable (fun z => z+b) from measurable_id.add_const b) D.continuous.measurable, hm,
    Measure.map_smul, (measurePreserving_add_right volume b).map_eq, abs_inv,
    ← show jac D = |LinearMap.det D.toLinearEquiv.toLinearMap| from rfl, ENNReal.ofReal_inv_of_pos (jac_pos D)]

theorem product_delta :
    Measure.pi (fun _ : ι => Measure.dirac (0:ℝ)) = Measure.dirac (0 : Modes ι) := by
  classical
  refine Measure.pi_eq fun s _ => ?_
  by_cases h : ∀ i, 0 ∈ s i
  · simp [Set.mem_pi, h]
  push_neg at h
  obtain ⟨i,hi⟩ := h
  have he : (0 : Modes ι) ∉ univ.pi s := fun hh => hi (hh i (mem_univ i))
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Measure.dirac_apply,hi])]
  simp [Measure.dirac_apply,he]

/-- Densities against Lebesgue measure transform by the same rule as
the distributional constraint. -/
def pull (D : Modes ι ≃L[ℝ] Modes ι) (b : Modes ι) (μ : Measure (Modes ι)) :=
  (ENNReal.ofReal (jac D))⁻¹ • μ.map (fun y => D.symm (y-b))

theorem constraint (D : Modes ι ≃L[ℝ] Modes ι) (b : Modes ι) :
    ENNReal.ofReal (jac D) • pull D b (Measure.pi fun _ : ι => Measure.dirac (0:ℝ)) =
      Measure.dirac (-(D.symm b)) := by
  have hm : Measurable (fun y => D.symm (y-b)) :=
    D.symm.continuous.measurable.comp (measurable_id.sub_const b)
  rw [product_delta, pull, smul_smul, ENNReal.mul_inv_cancel
    (ENNReal.ofReal_pos.mpr (jac_pos D)).ne' ENNReal.ofReal_ne_top, one_smul,
    Measure.map_dirac hm, zero_sub, map_neg]

theorem conditional_test (D : Modes ι ≃L[ℝ] Modes ι) (b : Modes ι)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (f : Modes ι → F) :
    (∫ z, f z ∂(ENNReal.ofReal (jac D) •
      pull D b (Measure.pi fun _ : ι => Measure.dirac (0 : ℝ)))) = f (-(D.symm b)) := by
  rw [constraint, integral_dirac]

end UV.NormalConstraint
