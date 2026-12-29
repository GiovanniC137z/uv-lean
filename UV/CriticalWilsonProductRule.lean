import UV.CriticalWilsonQuotient

/-! Differentiate the normalized response at the origin without assuming C³ regularity on a neighborhood. Work with f = q g and solve for the second derivative of q before differentiating it at zero. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.RelativeSoft.FlatPhoton
open UV.NextCurvatureLaw UV.HeatLinkMaxwell UV.HeatLinkGround UV.CellSpectrum UV.WilsonCharge
open UV.ChargeGrowth UV.HeatLinkDeterminant
open scoped NNReal Classical
attribute [local instance] Measure.Subtype.measureSpace
local notation "V" => OSFourSpace
open scoped Asymptotics
open Asymptotics
variable {A B:ℕ→ℂ} {f g:ℝ→ℂ}

variable {q:ℝ→ℂ}

def ThirdAt (f:ℝ→ℂ):Prop:=DifferentiableAt ℝ (deriv (deriv f)) 0

theorem derivatives (s:ContDiff ℝ 2 f):
    Differentiable ℝ f ∧ Differentiable ℝ (deriv f):=by
  have a:=(contDiff_nat_iff_iteratedDeriv (n:=2)).mp s
  exact ⟨s.differentiable (by norm_num),by simpa only [iteratedDeriv_one] using a.2 1 (by decide)⟩

variable (sq:ContDiff ℝ 2 q) (sg:ContDiff ℝ 2 g) (m:∀ x,f x=q x*g x)
include sq sg m

theorem one_deriv (x:ℝ):deriv f x=deriv q x*g x+q x*deriv g x:=by
  rw [funext m,deriv_fun_mul ((derivatives sq).1 x) ((derivatives sg).1 x)]

theorem two_deriv (x:ℝ):
    deriv (deriv f) x=deriv (deriv q) x*g x + deriv q x*deriv g x +
      (deriv q x*deriv g x+q x*deriv (deriv g) x):=by
  obtain ⟨q₀,q₁⟩:=derivatives sq
  obtain ⟨g₀,g₁⟩:=derivatives sg
  rw [funext (one_deriv sq sg m)]
  exact (((q₁ x).hasDerivAt.mul (g₀ x).hasDerivAt).add
    ((q₀ x).hasDerivAt.mul (g₁ x).hasDerivAt)).deriv

theorem quotient_third (d:∀ x,g x≠0) (u:ThirdAt f) (v:ThirdAt g):ThirdAt q:=by
  obtain ⟨q₀,q₁⟩:=derivatives sq
  obtain ⟨g₀,g₁⟩:=derivatives sg
  have y:deriv (deriv q)=fun x=>
      (deriv (deriv f) x-deriv q x*deriv g x-(deriv q x*deriv g x+q x*deriv (deriv g) x))*(g x)⁻¹:=by
    funext x
    rw [two_deriv sq sg m,←div_eq_mul_inv,eq_div_iff (d x)]
    ring
  unfold ThirdAt at *
  rw [y]
  have a:=(q₁ 0).mul (g₁ 0)
  exact ((u.sub a).sub (a.add ((q₀ 0).mul v))).mul ((g₀ 0).inv (d 0))

theorem three_deriv (u:ThirdAt q) (v:ThirdAt g):
    deriv (deriv (deriv f)) 0=deriv (deriv (deriv q)) 0*g 0 +
      3*deriv (deriv q) 0*deriv g 0 + 3*deriv q 0*deriv (deriv g) 0 +
      q 0*deriv (deriv (deriv g)) 0:=by
  obtain ⟨q₀,q₁⟩:=derivatives sq
  obtain ⟨g₀,g₁⟩:=derivatives sg
  have a:=(q₁ 0).hasDerivAt.mul (g₁ 0).hasDerivAt
  unfold ThirdAt at u v
  rw [funext (two_deriv sq sg m)]
  apply (((u.hasDerivAt.mul (g₀ 0).hasDerivAt).add a).add
    (a.add ((q₀ 0).hasDerivAt.mul v.hasDerivAt))).deriv.trans
  ring


end UV.CriticalWilson
