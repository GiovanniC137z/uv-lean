import UV.PhotonLimitSpaceCharge

/-! Spatial translation invariance of the full action via a joint change of the position and winding variables. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
namespace Space
variable {R:ℝ} (hr:0<R) (y:Spatial) {n:ℕ}

variable {B E:Background R}
include hr
theorem Shift.cycle (h:Shift B E y) (m σ g L q:ℝ) (k:ℕ):
    contribution m σ g R L q (Vacuum.read R E k)=
      contribution m σ g R L q (Vacuum.read R B k):=by
  have e (P:Vacuum.Path k):
      Vacuum.realPart m σ g R q (Vacuum.read R B k) (slide R y P)=
      Vacuum.realPart m σ g R q (Vacuum.read R E k) P:=by
    simp only [Vacuum.realPart,signed,cycle_eq,Vacuum.read,h.charge y]
  have u:=slide_law (n:=2*k+2) hr y L
  have t:=integral_map (μ:=polygons L R (2*k+2)) u.measurable.aemeasurable
    (real_meas m σ g R q (read_meas B k)).aestronglyMeasurable
  rw [u.map_eq] at t
  simp only [e] at t
  rw [contribution,contribution]
  exact congrArg (·/((k:ℝ)+1)) t.symm

theorem Shift.value (h:Shift B E y) (m σ g L q:ℝ):
    logAt m σ g R L q (Vacuum.read R E)=logAt m σ g R L q (Vacuum.read R B):=by
  exact congrArg Neg.neg (tsum_congr fun k=>h.cycle hr y m σ g L q k)

end Space
end UV.PhotonLimit
