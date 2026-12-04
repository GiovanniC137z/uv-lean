import UV.HeatLinkSourceContact
import UV.HeatLinkAffineRouting
import UV.HeatLinkInternalCutoff
import UV.WilsonChargeWickProjectionRouting

/-! From the labelled cycles, open paths and photon matching in a Berezin
coefficient to a simultaneous routing. One Fourier variable is shared by
both ends of a sewn photon. Each closed charged word has one circulation. -/
noncomputable section
open MeasureTheory Real Finset Set UV.SectorPlane
open scoped Matrix.Norms.L2Operator
namespace UV.HeatLinkMarks

abbrev Visit (G : Shape) := ((i : Fin G.cycles) × Fin (G.cycleLength i+1)) ⊕ ((i : Fin G.openLines) × Fin (G.openLength i))
def Visit.order {G : Shape} : Visit G → ℕ
  | .inl ⟨i,j⟩ => Fin.cases (G.anchorOrder i) (G.cycleOrder i) j
  | .inr ⟨i,j⟩ => G.openOrder i j

abbrev End (G : Shape) (x : ℕ) := (Fin G.photons × Bool) ⊕ Fin x
abbrev Occurrence (G : Shape) := (v : Visit G) × Fin (v.order+1)

structure ChordGraph (G : Shape) (b : NormalReciprocalBasis) (x : ℕ) where
  labels : Occurrence G ≃ End G x
  direction : End G x → UnitVector OSFourSpace
  probe : Fin x → NormalReciprocalLattice b
  source : Fin G.openLines → NormalReciprocalLattice b
  sink : Fin G.openLines → NormalReciprocalLattice b
  row : Fin G.openLines → Fin 4
  column : Fin G.openLines → Fin 4

namespace ChordGraph
variable {G : Shape} {b : NormalReciprocalBasis} {x : ℕ} (D : ChordGraph G b x)

def momentum (p : G.PhotonModes b) : End G x → NormalReciprocalLattice b
  | .inl (i,true) => p i
  | .inl (i,false) => -p i
  | .inr j => D.probe j

def step (v : Visit G) (p : G.PhotonModes b) := ∑ j,D.momentum p (D.labels ⟨v,j⟩)

def closedShift (p : G.PhotonModes b) (i : Fin G.cycles) (j : Fin (G.cycleLength i+1)) :=
  -Fin.partialSum (Fin.init (fun l : Fin (G.cycleLength i+1) => D.step (.inl ⟨i,l⟩) p)) j

def openShift (p : G.PhotonModes b) (i : Fin G.openLines) (j : Fin (G.openLength i)) :=
  -Fin.partialSum (fun l => D.step (.inr ⟨i,l⟩) p) j.castSucc

def conserved (p : G.PhotonModes b) : Prop :=
  (∀ i, ∑ j,D.step (.inl ⟨i,j⟩) p=0) ∧ ∀ i,D.source i-∑ j,D.step (.inr ⟨i,j⟩) p=D.sink i

def vertex (v : Visit G) (offset : OSFourSpace) (p : G.PhotonModes b) : Vertex v.order where
  directions j := D.direction (D.labels ⟨v,j⟩)
  transfers j := -(D.momentum p (D.labels ⟨v,j⟩) : OSFourSpace)
  incoming := offset

def routing : Routing G b where
  photonTests e := ⟨D.direction (.inl (e,true)), D.direction (.inl (e,false))⟩
  anchor i p := D.vertex (.inl ⟨i,0⟩) 0 p
  tails i p j := D.vertex (.inl ⟨i,j.succ⟩) (D.closedShift p i j.succ) p
  opens i p j := D.vertex (.inr ⟨i,j⟩) (D.openShift p i j) p
  firstMode i _ := D.source i
  lastMode i _ := D.sink i
  firstSpin := D.row
  lastSpin := D.column

def affineNegative : End G x → AffineMomentum G.photons
  | .inl (e,true) => ⟨0,fun j => if e=j then -1 else 0⟩
  | .inl (e,false) => ⟨0,fun j => if e=j then 1 else 0⟩
  | .inr j => ⟨-(D.probe j : OSFourSpace),fun _ => 0⟩

theorem negative_eval (p : G.PhotonModes b) (a : End G x) :
    (D.affineNegative a).eval p = -(D.momentum p a : OSFourSpace) := by
  rcases a with ⟨e,s⟩|j
  · cases s <;> simp [affineNegative,AffineMomentum.eval,momentum,ite_smul,Int.cast_ite]
  · simp [affineNegative,AffineMomentum.eval,momentum]

theorem controlled : D.routing.Controlled := by
  apply controlled_of_affine D.routing (fun _ => ⟨0,fun _ => 0⟩)
    (fun i j => D.affineNegative (D.labels ⟨.inl ⟨i,0⟩,j⟩))
  · intro i p
    simp [routing,vertex,AffineMomentum.eval]
  · intro i p j
    exact (D.negative_eval p _).symm

/-- This matrix element starts directly with the marked Wilson phase at a
positive-valence vertex, with the unfixed lift z integrated over all of R⁴. -/
def sourceVertex (v : Visit G) (p : G.PhotonModes b) (q : OSFourSpace) (m σ : ℝ) :=
  let port := fun j => (D.momentum p (D.labels ⟨v,j⟩) : OSFourSpace)
  let pol := fun j => D.direction (D.labels ⟨v,j⟩)
  propagator m σ q * ∫ z, (phase (q-∑ j,port j) z * ∏ j,chordLeg (pol j) (port j) 0 z) • spinKernel σ z

private theorem phase_zero_position (k : OSFourSpace) : phase k 0=1 := by simp [phase]

theorem vertex_read {σ : ℝ} (hσ : 0<σ) (v : Visit G) (p : G.PhotonModes b)
    (k off : OSFourSpace) (m : ℝ) :
    D.sourceVertex v p (k+off) m σ = (D.vertex v off p).block m σ k := by
  let port := fun j => (D.momentum p (D.labels ⟨v,j⟩) : OSFourSpace)
  let pol := fun j => D.direction (D.labels ⟨v,j⟩)
  have read := straight_chord_fourier hσ pol port (k+off-∑ j,port j) 0
  simp only [sub_add_cancel,zero_add,phase_zero_position,one_smul] at read
  unfold sourceVertex Vertex.block Vertex.contact
  dsimp only [vertex]
  congr 1
  refine read.trans ?_
  apply integral_congr_ae
  apply ae_of_all
  intro t
  simp only [port,pol,chordShift,zero_add,add_assoc]

end ChordGraph
end UV.HeatLinkMarks
