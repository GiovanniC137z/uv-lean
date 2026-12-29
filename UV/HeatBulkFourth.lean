import UV.HeatBulkLineMoment
import UV.HeatBulkHessian

/-! Uniform fourth-order expansion on every projected Fourier space. All constants depend only on the fixed readout depth and mass. -/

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

open PhotonLimit UV.RelativeSoft.Chord Fluctuation
variable (s:Finset MeanZeroMode)

def constant (a:ℝ) (hm:0<m):=error a hm (budget_nn (a:=a))+24*coefficient a hm^2
theorem constant_nn:0≤constant a hm:=add_nonneg (error_nn _ _) (mul_nonneg (by norm_num) (sq_nonneg _))

include hR
theorem finite_fourth (w:weak a hm e≤1/8) (u:Slots s→ℝ):
    |variance (commonGaussian 4) (projectedWeight hr ha e m s) (fun x=>pairing u (cut s x))-
       power u-e^2*hess ha m (finiteField hr a (fun i:s=>i.val) u)|≤
    constant a hm*e^4*power u:=by
  let W:=tilt hr hR ha e m s
  let k:=fun i:s=>i.val
  haveI:=W.probability
  have h:=clocks hr hR ha hm e s w
  have q:=Source.finite (cut_law s) (projected_cont hr hR ha e k m) (ceiling (m:=m) hr ha e s)
    u W (exponential hr ha e s m) (weak_nn hm e) w
    (projected_second hr hR ha hm e k Subtype.val_injective)
    (mark hr hR ha hm e k (cut s) u (cut_law s).measurable Subtype.val_injective h)
    (zero_direction hr hR ha e k u)
  apply q.trans_eq
  unfold weak constant
  ring

end Volume
end UV.HeatBulk
