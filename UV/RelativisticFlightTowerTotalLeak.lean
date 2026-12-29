import UV.RelativisticFlightTowerLeak

/-! Both changing signs and all momentum blocks are included in the Hilbert–Schmidt estimate. The harmonic bias is retained. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal Classical
open Product
namespace Model
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength SlabKernel
namespace Tower
namespace Hop
variable (D:Hop) (M:Model) (x:S)

theorem leaked:Summable (fun z:Label × D.index M x=>D.leak M x z.1 z.2) ∧
    (∑' z:Label × D.index M x,D.leak M x z.1 z.2)≤
    M.m⁻¹^2*(2*D.sizeBound)*Grid.shell 4 x:=by
  have a:=(D.mix_sum x).1.mul_left (M.m⁻¹^2)
  have b:Summable (fun i=>∑' j,D.leak M x i j):=a.of_nonneg_of_le
    (fun i=>tsum_nonneg (D.leak_nn M x i)) fun i=>(D.row M x i).2
  have c:Summable (fun z:Label × D.index M x=>D.leak M x z.1 z.2):=
    (summable_prod_of_nonneg (fun _=>D.leak_nn M x _ _)).mpr ⟨fun i=>(D.row M x i).1,b⟩
  refine ⟨c,?_⟩
  rw [c.tsum_prod]
  apply (b.tsum_le_tsum (fun i=>(D.row M x i).2) a).trans
  rw [tsum_mul_left,mul_assoc]
  exact mul_le_mul_of_nonneg_left (D.mix_sum x).2 (sq_nonneg _)

abbrev Mode:=Σ k:Site,D.index M (M.charged k)
abbrev Free:=Site × Label
def loss (j:Σ k:Site,D.index M (M.charged k)):ℝ:=∑' i:Label,D.leak M (M.charged j.1) i j.2

theorem across {K I:Type} {J:K→Type} (f:∀ k,I→J k→ℝ)
    (g:K→ℝ) (hg:Summable g) (b:∀ k i j,0≤f k i j)
    (e:∀ k,Summable (fun z:I × J k=>f k z.1 z.2) ∧
      (∑' z:I × J k,f k z.1 z.2)≤g k):
    Summable (fun j:Σ k,J k=>∑' i,f j.1 i j.2):=by
  apply (summable_sigma_of_nonneg (fun j=>tsum_nonneg fun i=>b j.1 i j.2)).mpr
  refine ⟨fun k=>(e k).1.prod_symm.prod,?_⟩
  refine hg.of_nonneg_of_le (fun k=>tsum_nonneg fun j=>tsum_nonneg fun i=>b k i j) fun k=>?_
  obtain ⟨p,q⟩:=e k
  rw [p.tsum_prod,←p.tsum_comm] at q
  exact q

theorem loss_finite:Summable (D.loss M):=by
  have h:Summable (fun k:Site=>Grid.shell 4 (M.charged k)):=
    (Grid.clipped M.spacings M.bias (by norm_num : ((3:ℕ):ℝ)<4)).1
  exact across (fun k:Site=>D.leak M (M.charged k)) _
    (h.mul_left (M.m⁻¹^2*(2*D.sizeBound))) (fun k=>D.leak_nn M (M.charged k))
    (fun k=>D.leaked M (M.charged k))

end Hop
end Tower
end Model
end UV.OpticalMoment
