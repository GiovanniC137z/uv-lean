import UV.OpticalEndpointFormPairing

/-! Closed-form perturbation on the full completion of the diagonal graph. The constant pays one extra unit in the shifted lower bound. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

open UniformSpace UniformSpace.Completion ContinuousLinearMap
variable {D X:Type} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  {ι:D→ₗ[ℂ] X} {q:D→D→ℂ}
variable {b:D→D→ℂ} {s:ℝ}


structure Principal (ι:D→ₗ[ℂ] X) (q:D→D→ℂ) : Prop extends Pairing q where
  faithful:Function.Injective ι
  total:DenseRange ι
  nn:∀ x,0≤(q x x).re
  column:∀ y,∃ d:ℝ,∀ x,(q x y).re≤d*‖ι x‖

def Relative (ι:D→ₗ[ℂ] X) (q b:D→D→ℂ) (s:ℝ):Prop:=
  1≤s ∧ ∀ x,|(b x x).re|≤(q x x).re/2+(s-1)*‖ι x‖^2

variable (p:Principal ι q) (h:Relative ι q b s)
include p h

omit p in
theorem principal_lower (x:D):
    ‖ι x‖^2+(q x x).re/2≤(shifted ι q b s x x).re:=by
  rw [shifted_re]
  linarith [(abs_le.mp (h.2 x)).1]

theorem relative_control (x:D):
    (shifted ι q b s x x).re≤2*(q x x).re+2*s*‖ι x‖^2:=by
  rw [shifted_re]
  linarith [(abs_le.mp (h.2 x)).2,p.nn x,sq_nonneg ‖ι x‖]

theorem perturb (a:Pairing b):Trial ι (shifted ι q b s):=by
  have u:Pairing (shifted ι q b s):=(p.toPairing.plus a).plus ((Pairing.pull ι).times s)
  have lo:∀ x,‖ι x‖^2≤(shifted ι q b s x x).re:=fun x=>
    le_trans (le_add_of_nonneg_right (div_nonneg (p.nn x) zero_le_two)) (principal_lower h x)
  refine ⟨p.faithful,p.total,u.swap,u.add,u.scale,lo,4+2*s,fun y=>?_⟩
  obtain ⟨d,k⟩:=p.column y
  refine ⟨4*d+4*s*‖ι y‖,fun x=>?_⟩
  have r: ‖ι x‖^2≤‖ι (x-y)‖^2+2*‖ι y‖*‖ι x‖:=by
    rw [map_sub,norm_sub_sq (𝕜:=ℂ)]
    have a: RCLike.re ⟪ι x,ι y⟫≤‖ι x‖*‖ι y‖:=
      (Complex.re_le_norm _).trans (norm_inner_le_norm ..)
    linarith [sq_nonneg ‖ι y‖]
  have v:=mul_le_mul_of_nonneg_left (r.trans (add_le_add (lo _) le_rfl))
    (show 0≤s by linarith [h.1])
  have l:=principal_lower h (x-y)
  rw [p.toPairing.expand] at l
  linarith only [relative_control p h x,v,l,k x,p.nn y,sq_nonneg ‖ι (x-y)‖]

end UV.WilsonForm
