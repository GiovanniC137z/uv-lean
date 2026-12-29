import UV.PhotonLimitTame
import UV.PhotonLimitMixedTable

/-! Almost-everywhere convergence of the measurable joint approximants suffices. The limit on the common good set is continuous at every time. -/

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


namespace Average
variable {G} (W:G.Average)
theorem tame (v w:Spatial):Tame (fun u=>W.kernel u v w):=by
  refine ⟨⟨slope (δ C q)*‖v‖*(slope (δ C q)*‖w‖),?_⟩,?_⟩
  · exact W.full.mono fun u b=>⟨(W.approach b v w).1,W.size b v w⟩
  apply aestronglyMeasurable_of_tendsto_ae atTop
    (fun n=>(W.table_joint n v w).aestronglyMeasurable)
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae W.full] with z h
  exact (W.approach h v w).2 _
end Average

end Family
end Cell
end UV.PhotonLimit
