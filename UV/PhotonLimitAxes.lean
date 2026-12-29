import UV.PhotonLimitTable
import UV.PhotonLimitBlendAlgebra

/-! Expansion in the three measured unit axes. The common spatial subsequence controls all polarizations, including momentum-dependent transverse ones. -/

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
open Parameters Mesh ConvexLimit
namespace Family
variable {P:Parameters} {C q:ℝ} (G:Family P C q)


theorem expand_axis (v:Spatial):v=∑ i,v i • (axis i).val:=by
  ext j
  fin_cases j <;> simp [Fin.sum_univ_three,axis,EuclideanSpace.single_apply]

theorem tab_axes (n:ℕ) (v w:Spatial) (t:ℝ) (u:Spatial):
    G.tab n v w t u=∑ j,∑ i,w j*v i*G.tab n (axis i).val (axis j).val t u:=by
  simp only [tab,Mesh.lift,Mesh.blank]
  split
  · conv_lhs =>
      rw [echo,expand_axis v,expand_axis w]
    simp only [echo,map_sum,map_smul,inner_sum,sum_inner,Finset.mul_sum,real_inner_smul_left,
      real_inner_smul_right]
    refine Finset.sum_congr rfl fun _ _=>Finset.sum_congr rfl fun _ _=>?_
    ring
  simp

namespace Average
variable {G} (W:G.Average)
def table (u v w:Spatial) (t:ℝ) (n:ℕ):=(W.B n).avg (fun i=>G.tab i v w t u)
def GoodPoint (u:Spatial):Prop:=u≠0 ∧ ∀ j:Channel,∃ z,Tendsto
    (fun n=>(W.B n).avg (fun i=>G.axisTable i j u)) atTop (𝓝 z)
theorem full:∀ᵐ u:Spatial ∂volume,W.GoodPoint u:=no_zero.and W.joint

theorem table_rat {u:Spatial} (a:W.GoodPoint u) (v w:Spatial) (t:ℚ):
    ∃ z,Tendsto (W.table u v w t) atTop (𝓝 z):=by
  choose z l using a.2
  refine ⟨∑ j,∑ i,w j*v i*z (i,j,t),?_⟩
  have h (n:ℕ):W.table u v w t n=∑ j,∑ i,w j*v i*W.table u (axis i).val (axis j).val t n:=by
    unfold table
    conv_lhs =>
      arg 2
      ext
      rw [tab_axes]
    simp only [Blend.sum,Blend.lin]
  rw [funext h]
  exact tendsto_finset_sum _ fun j _=>tendsto_finset_sum _ fun i _=>
    (l (i,j,t)).const_mul _
end Average

end Family
end Cell
end UV.PhotonLimit
