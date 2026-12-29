import UV.PhotonLimitRepresentation
import UV.PhotonLimitCross

/-! Each box mode is continuous in time, even as the piecewise constant spatial index jumps at cell boundaries. Finite convex averages are jointly measurable. -/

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


open ConvexLimit
theorem tab_time (n:ℕ) (v w u:Spatial):Continuous (fun t=>G.tab n v w t u):=by
  simp only [tab,Mesh.lift,Mesh.blank]
  by_cases h:key (G.S n).R u≠0
  · simp only [dif_pos h,echo]
    exact continuous_const.mul ((((G.D n).A.continuous).comp ((G.S n).pair_ct _ _)).inner continuous_const)
  simp only [dif_neg h];exact continuous_const

theorem tab_joint (n:ℕ) (v w:Spatial):
    Measurable (fun z:PairSpace×Spatial=>G.tab n v w (delay z.1) z.2):=by
  have a:=measurable_uncurry_of_continuous_of_measurable (u:=G.tab n v w)
    (G.tab_time n v w) (G.tab_meas n v w)
  exact a.comp (show Measurable (fun z:PairSpace×Spatial=>(delay z.1,z.2)) by unfold delay;fun_prop)

namespace Average
variable {G} (W:G.Average)
theorem table_joint (n:ℕ) (v w:Spatial):
    Measurable (fun z:PairSpace×Spatial=>W.table z.2 v w (delay z.1) n):=by
  simp only [table,Blend.scalar]
  exact Finset.measurable_fun_sum _ fun _ _=>(G.tab_joint _ v w).const_mul _
end Average

end Family
end Cell
end UV.PhotonLimit
