import UV.HeatBulkPulse
import UV.ZeroKuboRooted
import UV.ZeroHeatLift

/-! A single common width controls the unmarked lift and the second moment of the line integral. The physical heat kernel itself stays at width a. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
namespace Fluctuation
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω}
variable {c p q:ℝ}

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft.Chord
open Periodic FiniteHop UV.BoundedHop
variable {R a M:ℝ} {hr:0<R}


def cushion (a M:ℝ):=1+liftCost a 0+M*liftCost a 2
theorem cushion_pos (a:ℝ) (h:0≤M):0<cushion a M:=by
  have:=lift_cost_pos a 0
  have:=lift_cost_pos a 2
  unfold cushion
  positivity

theorem lift_room (ha:0<a) (h:0≤M) (z:V):
    liftSize a z≤cushion a M * liftSize (2*a) z ∧
    M*‖z‖^2*liftSize a z≤cushion a M * liftSize (2*a) z:=by
  have t:=lift_moment ha 0 z
  rw [pow_zero,one_mul] at t
  have s:=mul_le_mul_of_nonneg_left (lift_moment ha 2 z) h
  have n:=lift_nn (2*a) z
  have u:=lift_cost_pos a 0
  have d:=lift_cost_pos a 2
  unfold cushion
  constructor
  · exact t.trans (mul_le_mul_of_nonneg_right (by nlinarith) n)
  rw [←mul_assoc,←mul_assoc] at s
  exact s.trans (mul_le_mul_of_nonneg_right (by linarith) n)

def wiggle (t:ℝ) (s:Sign):ℝ:=match s with
  | none=>0
  | some true=>t
  | some false=>-t

structure Clocks (μ:Measure Ω) (M:ℝ) (F:Ω→Sign→Connection (frame hr)):Prop where
  nn : 0≤M
  signed : ∀ x s z v,line (F x s).A z v=wiggle (line (F x up).A z v) s
  measurable : ∀ z v,Measurable (fun x=>line (F x up).A z v)
  int : ∀ z v,Integrable (fun x=>line (F x up).A z v^2) μ
  bound : ∀ z v,(∫ x,line (F x up).A z v^2 ∂μ)≤M*‖v‖^2

theorem phase_steps (e r:ℝ) {z:ℂ} {b:ℝ} (hz:‖z‖≤b):
    Bound b (e^2*(r^2*b)) (fun s=>unit (e*wiggle r s)*z):=by
  have h:0≤b:=(norm_nonneg _).trans hz
  have n:unit (e*wiggle r none)*z=z:=by simp [wiggle,unit]
  refine ⟨fun s=>by rw [norm_mul,unit_size,one_mul];exact hz,fun s=>?_,?_⟩
  · rw [n,show unit (e*wiggle r s)*z-z=(unit (e*wiggle r s)-1)*z by ring,norm_mul]
    apply (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_le_mul (unit_lip _) hz (norm_nonneg _) (abs_nonneg _)) 2).trans
    rw [mul_pow,sq_abs,mul_pow]
    cases s with
    | none=>simp [wiggle];positivity
    | some i=>cases i <;> simp only [wiggle,neg_sq] <;> exact le_of_eq (by ring)
  rw [n]
  change ‖(unit (e*r)*z-z)+(unit (e*(-r))*z-z)‖≤_
  rw [mul_neg,show unit (e*r)*z-z+(unit (-(e*r))*z-z)=
    ((unit (e*r)-1)+(unit (-(e*r))-1))*z by ring,norm_mul]
  exact (mul_le_mul (unit_second _) hz (norm_nonneg _) (sq_nonneg _)).trans_eq (by ring)

end Fluctuation
end UV.HeatBulk
