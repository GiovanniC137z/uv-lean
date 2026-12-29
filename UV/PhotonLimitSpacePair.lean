import UV.PhotonLimitSpaceRotate

/-! Every rectangular panel is closed under the action on real quadratures, including all three transverse directions and the scalar channel. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
namespace Space
variable {R:ℝ} (hr:0<R) (y:Spatial) {n:ℕ}

variable (K:Mode→ℂ) (d:Panel) (u v:Sample)
def turnBack (K:Mode→ℂ) (k:Mode):=conj (K k)

theorem over_panel (f:Key→ℝ):
    ∑ i∈window d,f i=
      ∑ k:d.1,∑ l:Option (Fin 3),∑ j:d.2,∑ b:Bool,f (k,(b,l),j):=by
  rw [window,Finset.sum_map]
  simp only [Board,Port,Fintype.sum_prod_type,embed,Function.Embedding.coeFn_mk]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _=>Finset.sum_comm

theorem circle:SlabPhoton.cylinder (window d) (rotate K u) v=
    SlabPhoton.cylinder (window d) u (rotate (turnBack K) v):=by
  rw [SlabPhoton.cylinder,SlabPhoton.cylinder,over_panel,over_panel]
  refine Finset.sum_congr rfl fun k _=>Finset.sum_congr rfl fun l _=>
    Finset.sum_congr rfl fun j _=>?_
  exact dual (K k) (fun b=>u (k,(b,l),j)) (fun b=>v (k,(b,l),j))

theorem rotate_cost (h:∀ k,‖K k‖=1):SlabPhoton.cost (window d) (rotate K u)=
    SlabPhoton.cost (window d) u:=by
  rw [SlabPhoton.cost,SlabPhoton.cost,over_panel,over_panel]
  refine Finset.sum_congr rfl fun k _=>Finset.sum_congr rfl fun l _=>
    Finset.sum_congr rfl fun j _=>?_
  exact exact_pair (K k) (h k) (fun b=>u (k,(b,l),j))

end Space
end UV.PhotonLimit
