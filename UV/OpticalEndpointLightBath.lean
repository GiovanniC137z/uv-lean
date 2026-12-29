import UV.OpticalEndpointLightBudget
import Mathlib.Probability.Independence.Integration

/-! Free coordinates on the complement of one oscillator. Only marginal unit variance and independence from the radial position are used. No independence is required in the interacting state. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

variable {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω}
variable {I:Type} {R:Depth P} {L:Torus I}
open ProbabilityTheory

structure Bath (R:Depth P) (L:Torus I) where
  ξ:I→Ω→ℝ
  meas:∀ i,Measurable (ξ i)
  free:∀ i,IndepFun R.r (ξ i) P
  variance:∀ i,(∫ w,(ξ i w)^2 ∂P)=1
  moment:Integrable (fun w=>(R.r w)⁻¹^4) P

namespace Bath
variable (B:Bath R L) (e:ℝ)

def item (i:I) (w:Ω):ℝ:=gain (R.r w) e (L.k i)^2*B.ξ i w^2
theorem measurable (i:I):Measurable (B.item e i):=
  ((R.gain_meas e _).pow_const (2:ℕ)).mul ((B.meas i).pow_const _)
theorem nn (i:I) (w:Ω):0≤B.item e i w:=mul_nonneg (sq_nonneg _) (sq_nonneg _)

include B in
theorem one_int (i:I):Integrable (fun w=>gain (R.r w) e (L.k i)^2) P:=by
    apply Integrable.mono' (B.moment.const_mul (L.C e R.R)) (by
        exact ((R.gain_meas e _).pow_const (2:ℕ)).aestronglyMeasurable)
    filter_upwards [R.hit] with w p
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have v:=L.budget e p.1 p.2
    exact (v.1.le_tsum i (fun _ _=>sq_nonneg _)).trans v.2

theorem trace_card (i:I):
    Integrable (B.item e i) P ∧
      (∫ w,‖B.item e i w‖ ∂P)=∫ w,gain (R.r w) e (L.k i)^2 ∂P:=by
  let f:=fun r=>gain r e (L.k i)^2
  let g:=fun s:ℝ=>s^2
  have h:= (B.free i).comp (φ:=f) (ψ:=g) (by unfold f gain UV.RadialPhoton.depthDifference;fun_prop)
    (by unfold g;fun_prop)
  have a:Integrable (f ∘ R.r) P:=by
    exact B.one_int e i
  have b:Integrable (g ∘ B.ξ i) P:=by
    by_contra t
    exact zero_ne_one ((integral_undef t).symm.trans (B.variance i))
  refine ⟨h.integrable_mul a b,?_⟩
  simp_rw [Real.norm_of_nonneg (B.nn e i _)]
  exact (h.integral_mul_eq_mul_integral a.aestronglyMeasurable b.aestronglyMeasurable).trans
    (by rw [show (∫ w,(g ∘ B.ξ i) w ∂P)=1 from B.variance i,mul_one];rfl)
end Bath


end UV.RadialLight
