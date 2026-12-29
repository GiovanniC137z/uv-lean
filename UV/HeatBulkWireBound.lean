import UV.HeatBulkWire
import UV.HeatBulkForms

/-! The anisotropic comparison and the exact fourth-order estimate on an arbitrary real polarization. -/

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
open scoped Classical
variable (k:MeanZeroMode) (v:V)

include hR
def readingMode (hr:0<R) (hR:1≤R) (ha:0<a) (m e:ℝ) (k:MeanZeroMode):=
  (photon hr hR ha m e).comp (wire k)

theorem wire_comparison (w:weak a hm e<1):
    ‖v‖^2/(1+δmode a R hm e k)≤‖readingMode hr hR ha m e k v‖^2 ∧
    ‖readingMode hr hR ha m e k v‖^2≤‖v‖^2/(1-δmode a R hm e k):=by
  have s:=PhotonLimit.slot_sum (wire k v)
  have l (b:Bool):(∑' i,rate a R hm e (wire k v) i b)=
      ‖v‖^2/(if b then 1+δmode a R hm e k else 1-δmode a R hm e k):=by
    rw [←wire_sq k v,←s.tsum_eq,←tsum_div_const]
    apply tsum_congr
    intro i
    unfold rate
    by_cases h:i.1=k
    · rw [h]
    simp [wire_read,h]
  have d:=exact_form hr hR ha hm e w _ s.summable
  rw [l,l,←measured hr hR] at d
  exact d

theorem wire_four (w:weak a hm e≤1/8):
    |‖readingMode hr hR ha m e k v‖^2-‖v‖^2-e^2*jacobi (m:=m) hr ha (mask k) (data v)|≤
      constant a hm*e^4*‖v‖^2:=by
  have t:=uniform_four hr hR ha hm e (mask k) (data v) w
  rw [←trunc_norm,←clip_read hr ha,←measured hr hR] at t
  rw [←wire_sq k v]
  exact t

end Volume
end UV.HeatBulk
