import UV.ZeroBoxDerivedComponent

/-! Construct the source at a corner from an oriented photon graph.
A self-edge supplies two distinct labels. Transverse labels carry
the projector indices. The low scalar end is temporal and the
longitudinal coupling is expanded in the unit spatial frame.
The scalar endpoint phase only contributes on an open line. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit.Source

set_option maxHeartbeats 1200000

open UV.SectorPlane.CTPacketGraph
variable {E T : Type} {n : ℕ} [Fintype E] [Fintype T] [DecidableEq T]
  (G : CTPacketGraph E n) (L : E → CTPhoton)
local notation "End" => E × Bool
local notation "Corner" => Option (Fin n)
local notation "Leg" => (E × Bool) ⊕ T

def componentKind (e : CTPhoton) (s : Bool) (a : Fin 3) : Option (Fin 3) :=
  match e with
  | .transverse i j => some (if s then j else i)
  | .coulomb l r => match (if s then r else l) with
    | .low => none
    | _ => some a

theorem component_chosen (e : CTPhoton) (s : Bool) (a : Fin 3)
    (h : role e false s≠.free) : chosen (componentKind e s a)=role e false s := by
  cases e with
  | transverse i j => rfl
  | coulomb l r => cases s <;> cases l <;> cases r <;> first | rfl | exact (h rfl).elim

variable (indices : E × Bool → Fin 3) (outer : Kind T) (test : Finset T)

def polarizations : Kind Leg
  | .inl j => componentKind (L j.1) j.2 (indices j)
  | .inr i => outer i

open Classical in
def labels (c : Corner) : Finset Leg :=
  Finset.univ.filter (fun j => Sum.elim (fun e => corner G e=c) (fun i => i∈test) j)

omit [Fintype E] [Fintype T] [DecidableEq T] in
theorem open_free {c : Corner} (hc : G.openEnd c=true) :
    ∀ j : Leg,chargeRole G L c j=.free := by
  intro j
  cases j with
  | inl e => simp [chargeRole,hc,role]
  | inr => rfl

omit [DecidableEq T] in
theorem graph_incident {c : Corner} (hc : G.openEnd c=false) :
    Incident (polarizations L indices outer) (labels G test c).toList (chargeRole G L c) := by
  intro j hj
  cases j with
  | inr i => exact (hj rfl).elim
  | inl e =>
    have he : corner G e=c := by
      by_contra h
      exact hj (by simp [chargeRole,h])
    simp only [chargeRole,he,if_true,hc] at hj ⊢
    exact ⟨by simp [labels,he],component_chosen _ _ _ hj⟩

def fromGraph (c : Corner) : CornerData (chargeRole G L c (T:=T)) :=
  if h : G.openEnd c=true then .external (open_free G L h)
  else .loop (polarizations L indices outer) (labels G test c).toList
    (Finset.nodup_toList _) (graph_incident G L indices outer test (Bool.eq_false_iff.mpr h))

end UV.BoxLimit.Source
