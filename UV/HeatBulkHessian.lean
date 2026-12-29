import UV.HeatBulkRay
import UV.HeatBulkTransport

/-! The unit-charge Hessian is a true second derivative of the ordinary log determinant. The physical charge and test parameter multiply on every link. -/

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


theorem d₂ {f:ℝ→ℝ} (h:ContDiff ℝ ∞ f):Differentiable ℝ (deriv f):=by
  rw [←iteratedDeriv_one]
  exact h.differentiable_iteratedDeriv 1 (WithTop.coe_lt_coe.mpr (ENat.coe_lt_top 1))

theorem weight_smooth {b:Frame} (F:Connection b):
    ContDiff ℝ ∞ (fun t=>weightAt ha t m F):=
  Complex.reCLM.contDiff.comp (UV.CellSpectrum.scalarDet_smooth (position b)
    ha F.toField m F.smooth F.periodic)

theorem log_smooth {b:Frame} (F:Connection b):
    ContDiff ℝ ∞ (fun t=>logAt ha t m F):=
  (weight_smooth ha F).log fun t=>(weight_pos ha t m F).ne'

def hess {b:Frame} (ha:0<a) (m:ℝ) (F:Connection b):=
  deriv (deriv (fun t=>logAt ha t m F)) 0

theorem quadratic_charge {f:ℝ→ℝ} (h:ContDiff ℝ ∞ f) (e:ℝ):
    Tendsto (fun t=>(f (e*t)+f (e* -t)-2*f 0)/t^2) (𝓝[≠] 0)
      (𝓝 (e^2*deriv (deriv f) 0)):=by
  let g:=fun t=>deriv f (e*t)*e+deriv f (e* -t)* -e
  have a (t:ℝ):HasDerivAt (fun x=>f (e*x)+f (e* -x)) (g t) t:=by
    have d:=h.differentiable (by decide)
    have u:HasDerivAt (fun x=>e*x) e t:=by simpa using (hasDerivAt_id' t).const_mul e
    have v:HasDerivAt (fun x=>e* -x) (-e) t:=by simpa using (hasDerivAt_id' t).neg.const_mul e
    exact ((d _).hasDerivAt.comp t u).fun_add ((d _).hasDerivAt.comp t v)
  have b:HasDerivAt g (2*(e^2*deriv (deriv f) 0)) 0:=by
    have d:=d₂ h
    have u:HasDerivAt (fun x=>e*x) e 0:=by simpa using (hasDerivAt_id' (0:ℝ)).const_mul e
    have v:HasDerivAt (fun x=>e* -x) (-e) 0:=by simpa using (hasDerivAt_id' (0:ℝ)).neg.const_mul e
    convert (((d _).hasDerivAt.comp _ u).mul_const e).fun_add
      (((d _).hasDerivAt.comp _ v).mul_const (-e)) using 1
    simp only [neg_zero,mul_zero]
    ring
  simpa only [neg_zero,mul_zero,two_mul] using second_ratio a b (by simp [g])

include hR in
theorem zero_direction {I:Type} [Fintype I] (k:I→MeanZeroMode) (u:Slots I→ℝ):
    Tendsto (fun t=>delta (logProjected hr ha e m k) 0 u t/t^2) (𝓝[≠] 0)
      (𝓝 (e^2*hess ha m (finiteField hr a k u))):=by
  have s (t:ℝ):logProjected hr ha e m k (t • u)=logAt ha (e*t) m (finiteField hr a k u):=
    Charge.rescale (period_gap hr hR) ha e m t (scale hr k u t)
  have z:=s 0
  rw [mul_zero,zero_smul] at z
  simp only [delta,zero_add,zero_sub,←neg_smul,s,z]
  exact quadratic_charge (log_smooth ha _) e

end Volume
end UV.HeatBulk
