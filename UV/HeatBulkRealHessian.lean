import UV.HeatBulkHessian
import UV.ZeroHessianLimit

/-! The real log Hessian equals the connected complex derivative of the very same positive vacuum. Real charges may be rescaled before differentiation. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Periodic Harmonics Source
open scoped ContDiff
namespace Volume

variable {R a m:ℝ} (hr:0<R) (hR:1≤R) (ha:0<a) (hm:0<m) (e:ℝ)


open UV.MaxwellTranslation

theorem log_second {f:ℝ→ℝ} (h:ContDiff ℝ ∞ f) (hf:∀ x,f x≠0):
    (connected (fun x=>(f x:ℂ))).re=deriv (deriv (fun t=>Real.log (f t))) 0:=by
  have d (x):HasDerivAt f (deriv f x) x:=(h.differentiable (by decide) x).hasDerivAt
  have z:deriv (fun t=>Real.log (f t))=deriv f / f:=funext fun x=>((d x).log (hf x)).deriv
  have e:deriv (fun x=>(f x:ℂ))=fun x=>Complex.ofReal (deriv f x):=funext fun x=>(d x).ofReal_comp.deriv
  have b:HasDerivAt (deriv f) (deriv (deriv f) 0) 0:=(d₂ h 0).hasDerivAt
  rw [MaxwellTranslation.connected,show 2=1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one,e,b.ofReal_comp.deriv,z,
    (b.div (d 0) (hf 0)).deriv,←Complex.ofReal_div,←Complex.ofReal_div,←Complex.ofReal_pow,
    ←Complex.ofReal_sub,Complex.ofReal_re]
  have h₀:=hf 0
  rw [div_pow]
  field_simp
  ring

theorem rescaled {b:Frame} (hb:Spaced b) {F G:Connection b} (t:ℝ)
    (u:∀ p,F.A p=t • G.A p):
    hess ha m F=t^2*hess ha m G:=by
  let f:=fun x=>logAt ha x m G
  have h:ContDiff ℝ ∞ f:=log_smooth ha G
  have d (x:ℝ):HasDerivAt (fun r=>r*t) t x:=by simpa using (hasDerivAt_id' x).mul_const t
  have e:deriv (fun r=>f (r*t))=fun x=>deriv f (x*t)*t:=funext fun x=>
    (((h.differentiable (by decide) _).hasDerivAt).comp x (d x)).deriv
  have id:(fun r=>logAt ha r m F)=fun r=>f (r*t):=funext fun x=>Charge.rescale hb ha x m t u
  have r:=(((d₂ h _).hasDerivAt.comp (0:ℝ) (d 0)).mul_const t).deriv
  simp only [Function.comp_def,zero_mul] at r
  rw [hess,id,e,r]
  change deriv (deriv f) 0*t*t=t^2*deriv (deriv f) 0
  ring

end Volume
end UV.HeatBulk
