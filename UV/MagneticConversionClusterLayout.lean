import UV.MagneticConversionClusterBlockPrice
import UV.MagneticConversionClusterRouting

/-! All normal cumulant blocks in one diagram after stripping their translation deltas. The number of blocks, their valences and all adjacency data are arbitrary. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open Matrix ProbabilityTheory
open scoped MatrixOrder
namespace Cluster
variable {ι:Type} [Fintype ι] [DecidableEq ι]
open UV.SectorPlane
local notation "S" => Spatial

structure Layout (b:ℕ) where
  part:Fin b→Block

namespace Layout
variable {b:ℕ} (G:Layout b) (P:Depth) (F:Field)

abbrev Inc:=Σ i:Fin b,(G.part i).Slot
abbrev Centers:=∀ i:Fin b,(G.part i).Pos
abbrev Times:=∀ i:Fin b,(G.part i).Site→ℝ

def extract (p:G.Inc→S) (i:Fin b) (j:(G.part i).Slot):S:=p ⟨i,j⟩

def integrand (t:G.Times) (p:G.Inc→S) (x:G.Centers):ℂ:=
  ∏ i:Fin b,(G.part i).kernel P F (t i) (G.extract p i) (x i)

def spatial (t:G.Times) (p:G.Inc→S):ℂ:=
  ∏ i:Fin b,(G.part i).amplitude P F (t i) (G.extract p i)

def shapes (x:G.Centers):ℝ:=∏ i:Fin b,shape (x i)

theorem shapes_pos (x:G.Centers):0≤G.shapes x:=
  Finset.prod_nonneg (fun _ _=>(weight_pos _ (norm_nonneg _)).le)

theorem shapes_i:Integrable G.shapes:=by
  exact Integrable.fintype_prod_dep (E:=fun i=>(G.part i).Pos) (f:=fun i=>shape (n:=(G.part i).n))
    (fun i=>shape_i _)

theorem price (N:ℕ):
    ∃ K:ℝ,0≤K ∧ ∀ t p x,‖G.integrand P F t p x‖≤
      K*(∏ j:G.Inc,weight N ‖p j‖)*G.shapes x:=by
  choose C h e using fun i=>(G.part i).priced P F N
  refine ⟨∏ i,C i,Finset.prod_nonneg (fun i _=>h i),fun t p x=>?_⟩
  rw [integrand,norm_prod]
  refine (Finset.prod_le_prod (fun _ _=>norm_nonneg _)
    (fun i _=>e i (t i) (G.extract p i) (x i))).trans_eq ?_
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Fintype.prod_sigma]
  rfl
end Layout


end Cluster
end UV.Conversion
