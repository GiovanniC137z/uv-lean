import UV.CoherentQuadratic
import UV.CompletionRootMagneticPhysicalFourier

/-! The one-kick integral has its physical momentum Jacobian, one factor per component. The product measure is translation invariant for every finite number of marks. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.CoherentVisit
open UV.SewnOverlap
variable {n h : ℕ} {w T : ℝ}



open UV.RootMagneticPhysicalFourier

def mp (n : ℕ) := physicalMomentumMeasure (Space n)
def momenta (h n : ℕ) := Measure.pi (fun _ : Fin h => mp n)
instance mps (n : ℕ) : SigmaFinite (mp n) := by unfold mp; infer_instance
instance mpr (n : ℕ) : (mp n).IsAddRightInvariant := by
  unfold mp physicalMomentumMeasure scaledMomentumMeasure
  infer_instance
instance momenta_s (h n : ℕ) : SigmaFinite (momenta h n) := by unfold momenta;infer_instance
instance momenta_r (h n : ℕ) : (momenta h n).IsAddRightInvariant := by unfold momenta;infer_instance

theorem gaussian_int (ht : 0<T) (n : ℕ) : Integrable (heat T) (mp n) :=
  (heat_integrable ht).smul_measure ENNReal.ofReal_ne_top

def factor (w : ℝ) (n : ℕ) := (w/(2*π))^((n:ℝ)/2)

theorem gaussian_factor (hw : 0<w) {v : ℝ} (hv : 0<v) (n : ℕ) :
    (∫ x,heat (v/(2*w)) x ∂mp n)=factor w n*v^(-(n:ℝ)/2) := by
  unfold mp heat
  rw [physical_gaussian_integral (by positivity)]
  unfold Space factor
  rw [finrank_euclideanSpace_fin]
  have e : ((2*π)^n)⁻¹ = (((2*π)^2)⁻¹) ^ ((n:ℝ)/2) := by
    rw [inv_rpow (by positivity),←rpow_natCast_mul (by positivity)]
    push_cast
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0),rpow_natCast]
  rw [e,neg_div,Real.rpow_neg hv.le,←Real.inv_rpow hv.le,
    ←Real.mul_rpow (by positivity) (by positivity),←Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  field_simp

theorem gaussian_first (hw : 0<w) (n : ℕ) :
    (∫ x,heat (1/(2*w)) x ∂mp n)=factor w n := by
  rw [gaussian_factor hw zero_lt_one,Real.one_rpow,mul_one]

end UV.CoherentVisit
