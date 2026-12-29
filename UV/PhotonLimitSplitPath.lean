import UV.PhotonLimitSplitLink
import UV.PhotonLimitSplitNoise

/-! Every lifted polygon belongs to the cut isometry and uses the original full path current. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
namespace Join
variable {R a:ℝ} (hr:0<R) (ha:0<a) (c:ℝ)

def probe {k:ℕ} (P:Vacuum.Path k):Input:=slots (feature_sum hr ha P)

variable {k:ℕ} (P:Vacuum.Path k)
theorem path_ok:Fits hr c (path hr a c P) (probe hr ha P) where
  mem i j:=by
    simp only [path,Finset.sum_apply]
    exact Submodule.sum_mem _ (fun _ _=>edge_mem hr a c _ _ _ _ _)
  old i:=by
    change feature hr a P i=_
    simp only [coord,path,Finset.sum_apply,root,Prod.fst_sum,inner_sum]
    exact Finset.sum_congr rfl fun _ _=>congrArg (inner ℝ (clockBasis i.2.2))
      (edge_old hr a c _ _ _ _ _).symm

theorem emit_sum {J:Type} [Fintype J] (n:ℕ) (a:J→Deck) (x:Triple):
    emit n (∑ j,a j) x=∑ j,emit n (a j) x:=by
  let T:Deck→ₗ[ℝ]ℝ:={ toFun:=fun v=>emit n v x,
                       map_add':=fun v w=>emit_add n v w x,
                       map_smul':=fun r v=>emit_smul n r v x }
  exact map_sum T _ _

theorem full_probe:(whiteMap canonical (probe hr ha P):Sample→ℝ)=ᵐ[white Key]
    (fun x=>actual hr ha k (P,x)):=exact_ae hr ha P

end Join
end UV.PhotonLimit
