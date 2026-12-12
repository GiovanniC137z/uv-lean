import UV.CommonSinkSewing

/-! Construct the open words directly from the same incidence data.
A single bijection assigns the root half-edges to the ordered contacts
of all the open chains. The integration variable k is the momentum at
the right packet. At contact i the left inverse sees k plus every step
from i to the end. This is the source routing with a translated origin. -/
noncomputable section
open MeasureTheory UV.HeatLinkMarks UV.SectorPlane
namespace UV.CommonSink.Data
variable {E X V : Type} [Fintype E] [Fintype X] {n : ℕ}
  (G : Data E X n)

abbrev Root := HeatSlots G.s G.d G.ext none

def rootDirection : G.Root → UnitVector OSFourSpace :=
  Sum.elim (Sum.elim (fun i => G.left i.val) (fun i => G.right i.val)) (fun i => G.outer i.val)

variable [DecidableEq E] (R : WilsonIncidenceBasis (Row G.s G.d))

def rootTransfer : G.Root → Chart R → OSFourSpace :=
  Sum.elim (Sum.elim (fun i z => R.flow G.offset z i.val) (fun i z => -R.flow G.offset z i.val))
    (fun i _ => G.p i.val)

theorem measurable_rootTransfer (i : G.Root) : Measurable (G.rootTransfer R i) := by
  rcases i with (i|i)|i
  · exact R.measurable_flow _ _
  · exact (R.measurable_flow _ _).neg
  · exact measurable_const

variable (l : V → ℕ) (r : (v : V) → Fin (l v) → ℕ)
  (slots : ((v : V) × (i : Fin (l v)) × Fin (r v i + 1)) ≃ G.Root)
include slots

def step (v : V) (i : Fin (l v)) (z : Chart R) :=
  ∑ j, G.rootTransfer R (slots ⟨v,i,j⟩) z

theorem measurable_step (v : V) (i : Fin (l v)) : Measurable (G.step R l r slots v i) :=
  Finset.measurable_sum _ fun _ _ => G.measurable_rootTransfer R _

def route (v : V) : OpenHeatRoute (Chart R) (r v) where
  directions i j := G.rootDirection (slots ⟨v,i,j⟩)
  incoming i z := ∑ t with i ≤ t, G.step R l r slots v t z
  transfers i j z := -G.rootTransfer R (slots ⟨v,i,j⟩) z
  last _ := 0
  total z := ∑ t, G.step R l r slots v t z
  incoming_measurable _ := Finset.measurable_sum _ fun _ _ => G.measurable_step R l r slots v _
  transfers_measurable _ _ := (G.measurable_rootTransfer R _).neg
  last_measurable := measurable_const
  total_measurable := Finset.measurable_sum _ fun _ _ => G.measurable_step R l r slots v _

/-- With the common positive width and height, all independent photon
variables and every open packet momentum have one joint absolute integral. -/
theorem common_sink_slots [Fintype V] [Nonempty V] (N : G.Bridgeless)
    {a m : ℝ} (ha : 0<a) (hm : 0<m) (e : ℝ) (φ ψ : V → WilsonPacket) :
    let W := G.route R l r slots
    Integrable (wilsonJointFactors (G.weight R a m e) (fun j z k =>
      wilsonPacketPair (φ j) (ψ j) k ((W j).total z) ((W j).word m a z k))) :=
  G.common_sink R N ha hm ha e l r (G.route R l r slots) φ ψ
end UV.CommonSink.Data
