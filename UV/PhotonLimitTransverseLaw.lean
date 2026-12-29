import UV.PhotonLimitLongitudinal

/-! All spatial gradients vanish as L² random variables, independently of the charge in the admitted interval. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
open Join Comparison
namespace Cell
open Parameters Mesh
namespace Family
variable {P:Parameters} {C q:ℝ} (G:Family P C q)

set_option synthInstance.maxHeartbeats 120000


theorem grad_zero (f:Profile) (g:Tests):maxwellForm (grad f) g=0:=by
  rw [maxwellForm,Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _=>?_
  rw [←integral_finset_sum _ (fun i _=>free_integrable (axis i).val (axis j).val (grad f i) (g j))]
  simp only [grad_sum,integral_zero]

theorem transverse (f:Profile):G.potential (grad f) plain=0:=by
  have h:=(G.maxwell_tests (grad f)).2.2 G.small
  rw [grad_zero,zero_div] at h
  exact norm_eq_zero.mp (by nlinarith)

end Family
end Cell
end UV.PhotonLimit
