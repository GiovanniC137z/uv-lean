import UV.PhotonLimitSplitBank

/-! The actual temporal segment at the departure position and the lifted arrival hop in the cut chart. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
namespace Join
variable {R:ℝ} (hr:0<R) (a c:ℝ)

def node {k:ℝ} (hk:0<k) (c t:ℝ) (j:Option (Fin 3)):Pack:=
  atom hk c j (sideOf c t) |t-c|

def edge (hr:0<R) (a c:ℝ) (w:Wind) (x y:Step):Deck:=fun k j=>
  match j.2 with
  | none=>(unitMass R * part j.1 (harmonic R k x.2*(gain R a k/freq R k:ℝ))) •
      (node (freq_pos hr k) c y.1 none-node (freq_pos hr k) c x.1 none)
  | some l=>(unitMass R * Vacuum.mean R x (push R w x y) k j.1 * beam R a k l (push R w x y)) •
      node (freq_pos hr k) c y.1 (some l)

variable (w:Wind) (x y:Step)
theorem edge_mem (k:Mode) (j:Port):edge hr a c w x y k j∈room (freq_pos hr k) c j.2:=by
  rcases j with ⟨r,_|l⟩
  · exact (room (freq_pos hr k) c none).smul_mem _ ((room (freq_pos hr k) c none).sub_mem
      (atom_mem (freq_pos hr k) c none _ (abs_nonneg (y.1-c)))
      (atom_mem (freq_pos hr k) c none _ (abs_nonneg (x.1-c))))
  exact (room (freq_pos hr k) c (some l)).smul_mem _
    (atom_mem (freq_pos hr k) c (some l) _ (abs_nonneg (y.1-c)))

theorem edge_old (k:Mode) (j:Port):
    root (edge hr a c w x y k j)=linkSource hr a w x y k j:=by
  rcases j with ⟨r,_|l⟩ <;>
    simp only [edge,node,root,Prod.smul_fst,Prod.fst_sub,atom,expand,place,gate_sub,
      linkSource,verticalSource,horizontalSource]

def path {k:ℕ} (P:Vacuum.Path k):Deck:=
  ∑ i,edge hr a c (P.1 i) (P.2 i) (P.2 (finRotate _ i))

end Join
end UV.PhotonLimit
