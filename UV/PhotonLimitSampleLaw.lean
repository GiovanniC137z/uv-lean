import UV.PhotonLimitTemperedVector
import UV.PhotonLimitTransverseLaw
import UV.PhotonLimitSpectralForm

/-! Realization on transverse tempered distributions. The same samples annihilate every spatial gradient, including gradients selected after the null event was discarded. -/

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


def smearing (i:Fin 3):Tests→L[ℝ] Profile:=restore.comp (ContinuousLinearMap.proj i)
def component (i:Fin 3) (x:Event):=G.X (point (axis i).val x)

theorem potential_repr (f:Tests):
    G.potential f plain=∑ i,∫ x,(smearing i f) x • G.component i x:=by
  change (limit G.law) (∑ i,G.channel f plain i)=_
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _=>?_
  exact G.beam_target (restore (f i)) (axis i).val plain

theorem potential_law:G.law.Realized (fun f=>G.potential f plain) grad:=
  G.law.vector volume smearing G.component
    (fun _=>G.field_ct.comp (point_ct _))
    (fun i=>⟨slope (δ C q)*cost (axis i).val,fun x=>G.field_bound (point (axis i).val x)⟩)
    _ G.potential_repr grad G.transverse

end Family
end Cell
end UV.PhotonLimit
