import UV.OpticalEndpointFormEntry
import UV.OpticalEndpointFormCreation

/-! Young inequality for the genuine smeared creation row. The relative constant is arbitrary and uniform in all finite sets. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

open UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
namespace Band
variable {I K Γ:Type} [LinearOrder K]
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω} (P:HilbertBasis Γ ℂ (Lp ℂ 2 μ))
variable {p h:I→K} (ip:Function.Injective p) (ih:Function.Injective h)

theorem row_young {m a:ℝ} (hm:0<m) (ha:0≤a) (u v:ℝ):
    u*(√a*v)≤m/4*u^2+1/m*a*v^2:=by
  field_simp
  nlinarith [sq_nonneg (m*u-2*√a*v),congrArg (fun z=>z*v^2) (sq_sqrt ha)]

def occupation (p:I→K) (F:Finset I) (z:Matter K):ℝ:=∑ i∈F,‖annihilator (p i) z‖^2
include ip ih
theorem raise_bound (f:I→I→ℂ) {B m:ℝ} (hm:0<m)
    (b:∀ F G:Finset I,∑ i∈F,∑ j∈G,‖f i j‖^2≤B)
    (t:Ω) (x y:Test K Γ):
    ‖raise P p h f t x y‖≤m/4*occupation p (rows ip x) (read P t x)+
      1/m*B*‖read P t y‖^2:=by
  rw [rectangle P ip ih]
  refine (norm_sum_le ..).trans ?_
  calc
    _≤∑ i∈rows ip x,(m/4*‖annihilator (p i) (read P t x)‖^2+
        1/m*(∑ j∈rows ih x,‖f i j‖^2)*‖read P t y‖^2):=by
      refine Finset.sum_le_sum fun i _=>?_
      exact (row_pair ih (f i) _ _ _).trans
        (row_young hm (Finset.sum_nonneg fun _ _=>sq_nonneg _) _ _)
    _≤_:=by
      rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul,←Finset.mul_sum]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (b _ _) (by positivity)) (sq_nonneg _))

end Band

end UV.WilsonForm
