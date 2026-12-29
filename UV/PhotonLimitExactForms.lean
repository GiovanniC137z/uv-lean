import UV.PhotonLimitUndo
import UV.PhotonLimitSandwich
import UV.PhotonLimitTameKernel

/-! The comparison is to the unsmoothed transverse Maxwell kernel, with the matching Fourier measure for the interacting two-point function. The auxiliary profile disappears exactly. -/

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


def maxwell (v w:Spatial) (f g:Profile) (u:Spatial):=raw (fun ξ=>core ξ v w) f g u
def maxwellForm (f g:Tests):=∑ i,∑ j,∫ u,maxwell (axis i).val (axis j).val (f i) (g j) u

theorem free_exact (f g:Tests):free f g=maxwellForm f g:=by
  refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>?_
  exact (tame_free (axis i).val (axis j).val).transfer (f i) (g j)

theorem free_integrable (v w:Spatial) (f g:Profile):Integrable (maxwell v w f g):=
  (tame_free v w).raw_int f g

theorem maxwell_tests (f:Tests):
    G.law.mean (G.potential f plain)=0 ∧ Between (δ C q) (maxwellForm f f) (‖G.potential f plain‖^2):=by
  rw [←free_exact];exact G.comparison f

theorem beam_cov (f g:Profile) (v:Spatial):
    ⟪(G.beam f v plain).2,(G.beam g v plain).2⟫=
    ∫ z:PairSpace,weight f g z*⟪G.X (point v z.1),G.X (point v z.2)⟫:=by
  rw [beam_target,beam_target]
  exact product_pair f g (G.field_ct.comp (point_ct v)) (G.field_ct.comp (point_ct v))
    ((limit G.law).integrable_comp (G.ray_int f v plain))
    ((limit G.law).integrable_comp (G.ray_int g v plain))

namespace Average
variable {G} (W:G.Average)
theorem scalar_pair (f g:Profile) (v:Spatial):
    ⟪(G.beam (restore f) v plain).2,(G.beam (restore g) v plain).2⟫=
    ∫ u,raw (fun ξ=>W.kernel ξ v v) f g u:=by
  rw [beam_cov,←(W.tame v v).transfer]
  apply integral_congr_ae
  filter_upwards with z
  rw [point,point,W.two_point]
  rfl
end Average

end Family
end Cell
end UV.PhotonLimit
