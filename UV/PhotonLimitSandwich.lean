import UV.PhotonLimitBeamFree
import UV.PhotonLimitLawTests

/-! Both Maxwell constants survive the ordered limits for every real vector test on the common probability law. -/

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


def free (f g:Tests):=∑ i,∑ j,form (restore (f i)) (restore (g j)) (axis i).val (axis j).val

theorem free_test (f g:Tests):Tendsto (fun n=>⟪G.wire f plain n,G.wire g plain n⟫) atTop (𝓝 (free f g)):=by
  simp only [wire_sum,sum_inner,free,channel]
  simp only [inner_sum]
  exact tendsto_finset_sum _ fun i _=>tendsto_finset_sum _ fun j _=>
    G.form_limit (restore (f i)) (restore (g j)) (axis i).val (axis j).val

theorem comparison (f:Tests):
    G.law.mean (G.potential f plain)=0 ∧ Between (δ C q) (free f f) (‖G.potential f plain‖^2):=by
  have h:=(G.wire_match f plain).tracks
  have s:=G.free_test f f
  simp only [real_inner_self_eq_norm_sq] at s
  exact ⟨tendsto_nhds_unique h.avg (tendsto_const_nhds.congr (fun n=>((G.cmp n) _).1.symm)),
    between_limit s (h.size.pow 2) (.of_forall fun n=>((G.cmp n) _).2)⟩

end Family
end Cell
end UV.PhotonLimit
