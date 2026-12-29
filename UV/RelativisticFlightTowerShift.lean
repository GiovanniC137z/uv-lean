import UV.RelativisticFlightTowerVisitBound
import UV.RelativisticFlightTowerLattice

/-! Integrating the chord fractions preserves a uniform summable translated envelope for all matrix entries. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal RealInnerProductSpace Classical
open UV.Flight
open Product
namespace Model
variable (M:Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength SlabKernel
namespace Tower
namespace Visits
variable {n:ℕ}
open UV.FixedShell

namespace Mark
variable {M} (A:Mark M n) (D:Hop)

variable (z:Modes Photon n) (t:ℝ) (x:S)
def tails (k:Site):=shell M A.draw (fun v=>x+A.delta z v) k

theorem translate_m:Measurable (fun v=>x+A.delta z v):=
  measurable_const.add (A.delta_m (z:=fun _=>z) measurable_const measurable_id)
theorem tails_le (k:Site):A.tails z x k≤1:=shell_le ..
theorem tails_nn (k:Site):0≤A.tails z x k:=shell_nn ..
theorem tails_paid:Summable (A.tails z x) ∧ (∑' k,A.tails z x k)≤capacity M:=
  complete M (A.translate_m z x)

theorem bound (i j:State) {a:ℝ} (h:0<a) (y:a≤(A.fee D).gain) (k:Site):
    ‖A.avg D z t (M.momentum k+x) i j‖≤(A.fee D).due M a z*A.tails z x k:=by
  rw [avg,tails,shell,←integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_of_nonneg (ae_of_all _ fun _=>norm_nonneg _)
      ((shell_i M (A.translate_m z x) k).const_mul _) (.of_forall fun v=>?_))
  simpa only [add_assoc] using A.mean_bound D z t (M.momentum k+x) v i j h y

theorem avg_int (i j:State):
    Integrable (fun v=>A.mean D z t x v i j) A.draw:=by
  have m:=A.mean_m D (t:=fun _=>t) (z:=fun _=>z) (x:=fun _=>x) (i:=fun _=>i) (j:=fun _=>j)
    measurable_const measurable_const measurable_const measurable_id measurable_const measurable_const
  apply Integrable.of_bound m.aestronglyMeasurable ((A.fee D).due M (A.fee D).gain z)
  exact .of_forall fun v=>(A.mean_bound D z t x v i j (A.fee D).pos le_rfl).trans
    (mul_le_of_le_one_right (Fee.paid ..) (Hop.shell_le _))

end Mark

end Visits
end Tower
end Model
end UV.OpticalMoment
