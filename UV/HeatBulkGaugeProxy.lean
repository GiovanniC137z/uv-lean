import UV.HeatBulkFreeSum
import UV.HeatBulkRealization

/-! The Fourier proxy is bounded by the square of a continuous Schwartz seminorm, uniformly in the volume. -/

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
open Detector PhotonLimit
open scoped Classical
namespace Model
variable (M:Model) (B:Box)
open Fourier Testing Tempered
set_option synthInstance.maxHeartbeats 150000

def width:=(∫ x:V,Tempered.tail volume x)
theorem width_nn:0≤width:=integral_nonneg fun _=>by unfold Tempered.tail;positivity

theorem fee_bound (F:Tests):fee F≤width*Model.gauge.w F:=by
  change (∑ i,∫ x,‖restore (F i) x‖)≤width*∑ i,control volume (restore (F i))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _=>?_
  exact (integral_mono (restore (F i)).integrable.norm ((tail_int volume).mul_const _)
    (dominates volume (restore (F i)))).trans_eq (integral_mul_const _ _)
theorem proxy_bound (F:Tests):proxy B F≤Detector.total*(width*Model.gauge.w F)^2:=
  (uniform_proxy B F).2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (fee_nn F) (fee_bound F) _) total_nn)
theorem price_at_zero:ContinuousAt (fun F=>Detector.total*(width*Model.gauge.w F)^2) 0:=
  continuousAt_const.mul ((continuousAt_const.mul Model.gauge.ct).pow 2)

end Model
end Volume
end UV.HeatBulk
