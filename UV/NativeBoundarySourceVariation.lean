import UV.SectorPlaneGaugeData
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! What fixed background data determine about a charged opening. The
constant-parameter identity allows a varying physical measure. A normalized
two-state comparison isolates the lost information in a second variation. -/
noncomputable section
namespace UV.PhysicalBoundary
open MeasureTheory MeasureTheory.Measure Real UV.SectorPlane
open scoped InnerProductSpace ENNReal

/-- Adjoining a fixed Newton parameter preserves the source function,
including when the physical boundary measure varies along the probe. -/
theorem fixed_parameter_source {Ω : Type*} [MeasurableSpace Ω] (G : ℝ) (μ : ℝ→Measure Ω)
    [∀ t, SFinite (μ t)] (F : ℝ→Ω×ℝ→ℝ) (meas : ∀ t, Measurable (F t)) :
    (fun t => ∫ z,F t z ∂((μ t).prod (Measure.dirac G))) =
      (fun t => ∫ x,F t (x,G) ∂μ t) := by
  funext t
  rw [Measure.prod_dirac,integral_map (by fun_prop) (meas t).aestronglyMeasurable]

/-- Unit-direction probe coordinate on the chosen Euclidean spatial
plane. At zero its value and the first derivative of both weights agree. -/
def upperWeight (moving : Bool) (t : ℝ) : ℝ :=
  if moving then 1/2 + (1-cos t)/8 else 1/2

private theorem weight_range (moving : Bool) (t : ℝ) :
    0 < upperWeight moving t ∧ upperWeight moving t < 1 := by
  cases moving <;> simp only [upperWeight,Bool.false_eq_true,if_false,if_true] <;>
    constructor <;> linarith only [neg_one_le_cos t,cos_le_one t]

def boundaryLaw (moving : Bool) (t : ℝ) : Measure Bool :=
  ENNReal.ofReal (upperWeight moving t) • Measure.dirac true +
    ENNReal.ofReal (1-upperWeight moving t) • Measure.dirac false

theorem boundary_probability (b : Bool) (t : ℝ) : IsProbabilityMeasure (boundaryLaw b t) := by
  constructor
  have range := weight_range b t
  simp only [boundaryLaw,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul,mul_one,←ENNReal.ofReal_add range.1.le (sub_nonneg.mpr range.2.le)]
  simp

theorem same_band (s : ℝ) (b : Bool) (t : ℝ) :
    (boundaryLaw b t).map (fun _ : Bool => s) = Measure.dirac s := by
  letI := boundary_probability b t
  rw [Measure.map_const,measure_univ,one_smul]

def boundaryCurrent (b : Bool) := if b then (1:ℝ) else 0

theorem boundary_mean (b : Bool) (t : ℝ) : (∫ z,boundaryCurrent z ∂boundaryLaw b t) = upperWeight b t := by
  have int (x : Bool) (c : ℝ) : Integrable boundaryCurrent (ENNReal.ofReal c • Measure.dirac x) :=
    (integrable_dirac (f:=boundaryCurrent) (a:=x) (by finiteness)).smul_measure ENNReal.ofReal_ne_top
  rw [boundaryLaw,integral_add_measure (int _ _) (int _ _),integral_smul_measure,integral_smul_measure,
    integral_dirac,integral_dirac]
  simp [boundaryCurrent,smul_eq_mul,ENNReal.toReal_ofReal (weight_range b t).1.le]

/-- Two everywhere-positive normalized boundary laws have identical
squared-frequency marginals and the same zero-field law and linear response.
The same physical unit probe has different quadratic responses. This tests
identifiability from the stated data; it assigns no native dynamics. -/
theorem boundary_contact_underdetermined (u : UnitVector Spatial) (s : ℝ) :
    let F := fun b (t : ℝ) => ∫ z,boundaryCurrent z ∂(boundaryLaw b ⟪t • u.val,u.val⟫_ℝ)
    (∀ b t, (boundaryLaw b t).map (fun _ : Bool => s) = Measure.dirac s) ∧
      boundaryLaw true 0 = boundaryLaw false 0 ∧
      F true 0 = F false 0 ∧ deriv (F true) 0 = 0 ∧ deriv (F false) 0 = 0 ∧
      deriv (deriv (F true)) 0 = 1/8 ∧ deriv (deriv (F false)) 0 = 0 := by
  intro F
  have key (b t) : F b t = upperWeight b t := by
    simp only [F,real_inner_smul_left,real_inner_self_eq_norm_sq,u.property,one_pow,mul_one,boundary_mean]
  have d (t : ℝ) : HasDerivAt (F true) (sin t/8) t := by
    have E : F true = fun x => 1/2+(1-cos x)/8 := funext (key true)
    rw [E]
    convert ((((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_cos t)).div_const 8).const_add (1/2:ℝ)) using 1
    ring
  have e : deriv (F true) = fun t => sin t/8 := funext fun t => (d t).deriv
  have C : F false = fun _ => (1/2:ℝ) := funext (key false)
  refine ⟨same_band s,?_,?_,?_,?_,?_,?_⟩
  · simp [boundaryLaw,upperWeight]
  · simp [key,upperWeight]
  · simp [e]
  · simp [C]
  · rw [e,((hasDerivAt_sin 0).div_const 8).deriv,cos_zero]
  · simp [C]

end UV.PhysicalBoundary
