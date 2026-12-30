import UV.SwitchedReturnShort

noncomputable section
namespace UV.ClosedReturn
open Set Filter Real MeasureTheory ProbabilityTheory UV.NeutralTipCharge UV.SectorPlane UV.NeutralTipMaxwell
open private midDepth from UV.ClosedReturnFourier
open private density_cap from UV.SwitchedReturnHeat
open private standard_radial_moment variance_measurable from UV.SwitchedReturnShort

def massMarks (κ : ℝ) := (gaussianReal 0 1).prod (heatStepLaw κ)
def larger (b τ v : ℝ) := b+sqrt (2*τ)*|v|
def cost (d κ b τ : ℝ) (n : ℕ) (a : ℝ×Spatial) :=
  let u := larger b τ a.1
  let z := sqrt b • a.2
  returnHalfVariance d b u τ z ^ n * twoBandDisplacementDensity (sqrt (κ*u)) (-z)

theorem cost_m (d κ b τ : ℝ) (hd : 0<d) (hb : 0<b) (ht : 0≤τ) (n : ℕ) :
    Measurable (cost d κ b τ n) := by
  let V := (2*π/d)^3
  have hv : 0<V := by unfold V;positivity
  let u := fun a : ℝ×Spatial => larger b τ a.1
  let z := fun a : ℝ×Spatial => sqrt b • a.2
  have up (a) : b≤u a := le_add_of_nonneg_right (by positivity)
  have mu : Measurable u := by unfold u larger;fun_prop
  have mz : Measurable z := by unfold z;fun_prop
  have mH : Measurable (fun a => returnHalfVariance d b (u a) τ (z a)) := by
    apply Measurable.div_const
    apply Measurable.sub
    · exact (variance_measurable hd hv measurable_const (fun _ => hb) mz).add
        (variance_measurable hd hv mu (fun a => hb.trans_le (up a)) mz.neg)
    apply Measurable.const_mul
    apply variance_measurable hd hv (by unfold midDepth; fun_prop) _ mz
    intro a; unfold midDepth; linarith [up a]
  exact (mH.pow_const n).mul (show Measurable (fun a => twoBandDisplacementDensity
    (sqrt (κ*u a)) (-(z a))) by unfold twoBandDisplacementDensity;fun_prop)

theorem scale_moment (n : ℕ) {x y v : ℝ} (hx : 0≤x) (hy : 0≤y) :
    (2*v^2*x+y)^n ≤ (x^n+y^n)*(2*v^2+1)^n := by
  have h : 2*v^2*x+y ≤ max x y*(2*v^2+1) := by
    nlinarith [le_max_right x y,mul_le_mul_of_nonneg_left (le_max_left x y) (sq_nonneg v)]
  apply (pow_le_pow_left₀ (by positivity) h n).trans
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rcases le_total x y with h|h
  · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
  · rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)

end UV.ClosedReturn
