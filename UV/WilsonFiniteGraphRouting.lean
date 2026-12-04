import UV.WilsonFiniteVisitCharacters
import UV.WilsonChargeWickProjectionRouting

/-! Charge-momentum routing for the fixed-visit (principal-inverse)
expansion. The incoming momentum of a hop is read from the next slot
on its path. The Wilson translation character uses this incoming
momentum. The free inverse uses the outgoing slot. Only a one-visit
closed trace contributes an independent short circulation to a
history Fourier frequency. -/

noncomputable section
namespace UV.WilsonCharge

open Finset Matrix UV.FurtherCurvatureShell

/-- One hop in a finite collection of short traces, long traces and open
chains. The short traces are grouped by their chosen Euclidean axis. -/
abbrev VisitSlot {t o : ℕ} (short : Fin 4 → ℕ) (long : Fin t → ℕ) (chain : Fin o → ℕ) :=
  ((j : Fin 4) × Fin (short j)) ⊕
    (((i : Fin t) × Fin (long i + 2)) ⊕ ((i : Fin o) × Fin (chain i)))

/-- Sources and targets of the internal photons, external Fourier marks
and fixed charged endpoints. A long length records its visits past the
first two. The short directions determine their own base momenta. -/
structure VisitGraph (n x t o : ℕ) (short : Fin 4 → ℕ) (long : Fin t → ℕ) (chain : Fin o → ℕ) where
  longAxis : (i : Fin t) → Fin (long i + 2) → Fin 4
  chainAxis : (i : Fin o) → Fin (chain i) → Fin 4
  direction : VisitSlot short long chain → Bool
  incoming : Fin n → VisitSlot short long chain
  outgoing : Fin n → VisitSlot short long chain
  externalHop : Fin x → VisitSlot short long chain
  externalMode : Fin x → TorusMode
  firstMode : Fin o → TorusMode
  lastMode : Fin o → TorusMode

namespace VisitGraph

variable {n x t o : ℕ} {s : Fin 4 → ℕ} {r : Fin t → ℕ} {c : Fin o → ℕ}
variable (G : VisitGraph n x t o s r c)

def axis : VisitSlot s r c → Fin 4
  | .inl a => a.1
  | .inr (.inl a) => G.longAxis a.1 a.2
  | .inr (.inr a) => G.chainAxis a.1 a.2

/-- The two ends of an internal photon deliver opposite transfers,
including when they belong to the same hop. -/
def transfer (p : Fin n → TorusMode) (v : VisitSlot s r c) : TorusMode :=
  edgeFlow G.outgoing G.incoming p v +
    ∑ a : Fin x, if G.externalHop a = v then G.externalMode a else 0

def longTransfer (p : Fin n → TorusMode) (i : Fin t) (a : Fin (r i + 2)) :=
  G.transfer p (.inr (.inl ⟨i,a⟩))

def openTransfer (p : Fin n → TorusMode) (i : Fin o) (a : Fin (c i)) :=
  G.transfer p (.inr (.inr ⟨i,a⟩))

/-- Net transfer on a closed component is zero. The open components
start and end on their prescribed Fourier labels. -/
def Conserved (p : Fin n → TorusMode) : Prop :=
  (∀ a : (j : Fin 4) × Fin (s j), G.transfer p (.inl a) = 0) ∧
  (∀ i : Fin t, ∑ a, G.longTransfer p i a = 0) ∧
  (∀ i : Fin o, routedChain (G.openTransfer p i) (G.firstMode i) (Fin.last (c i)) = G.lastMode i)

def longShift (p : Fin n → TorusMode) (i : Fin t) (a : Fin (r i + 2)) : TorusMode :=
  -Fin.partialSum (Fin.init (G.longTransfer p i)) a

def openMode (p : Fin n → TorusMode) (i : Fin o) (a : Fin (c i + 1)) : TorusMode :=
  routedChain (G.openTransfer p i) (G.firstMode i) a

def rowMode (p : Fin n → TorusMode) (k : Fin t → TorusMode)
    (l : (j : Fin 4) → Fin (s j) → TorusMode) : VisitSlot s r c → TorusMode
  | .inl a => l a.1 a.2
  | .inr (.inl a) => k a.1 + G.longShift p a.1 a.2
  | .inr (.inr a) => G.openMode p a.1 a.2.castSucc

def colMode (p : Fin n → TorusMode) (k : Fin t → TorusMode)
    (l : (j : Fin 4) → Fin (s j) → TorusMode) : VisitSlot s r c → TorusMode
  | .inl a => l a.1 a.2
  | .inr (.inl a) => k a.1 + G.longShift p a.1 (a.2 + 1)
  | .inr (.inr a) => G.openMode p a.1 a.2.succ

theorem local_transfer (p : Fin n → TorusMode) (hp : G.Conserved p)
    (k : Fin t → TorusMode) (l : (j : Fin 4) → Fin (s j) → TorusMode) (v : VisitSlot s r c) :
    G.rowMode p k l v - G.colMode p k l v = G.transfer p v := by
  rcases v with a | (⟨i,a⟩ | ⟨i,a⟩)
  · simpa only [rowMode, colMode, sub_self] using (hp.1 a).symm
  · have route := ((cycleRoutingEquiv (G.longTransfer p i) (hp.2.1 i)) (k i)).property a
    simpa only [rowMode, colMode, longShift, cycleRoutingEquiv, routedChain, ← sub_eq_add_neg,
      longTransfer] using route
  · exact ((chainRoutingEquiv (G.openTransfer p i)) (G.firstMode i)).property a

/-- On closed paths the local conservation equations characterize precisely
the single free circulation per component. An open path is fixed by its
incoming endpoint. This is independent of regulators and length averaging. -/
theorem unique_long_modes (p : Fin n → TorusMode) (i : Fin t)
    (K : Fin (r i + 2) → TorusMode) :
    cycleTransfers (G.longTransfer p i) K ↔
      (∑ a, G.longTransfer p i a) = 0 ∧
      K = fun a => K 0 + G.longShift p i a := by
  simpa only [longShift, ← sub_eq_add_neg, routedChain] using
    (cycle_transfer_iff (G.longTransfer p i) K)

def phaseAt (p : Fin n → TorusMode) (k : Fin t → TorusMode)
    (l : (j : Fin 4) → Fin (s j) → TorusMode) (j : Fin 4) : ℤ :=
  ∑ v : VisitSlot s r c, if G.axis v = j then
    wilsonHopSign (G.direction v) * G.colMode p k l v j else 0

/-- Each independent short circulation enters only in its own signed
axial component. All other offsets are independent of these circulations. -/
theorem phase_separates_short (p : Fin n → TorusMode) (k : Fin t → TorusMode)
    (l : (j : Fin 4) → Fin (s j) → TorusMode) (j : Fin 4) :
    G.phaseAt p k l j =
      (∑ a : Fin (s j), wilsonHopSign (G.direction (.inl ⟨j,a⟩)) * l j a j) +
        G.phaseAt p k (fun _ _ => 0) j := by
  classical
  simp only [phaseAt, Fintype.sum_sum_type, Fintype.sum_sigma, axis, colMode, Pi.zero_apply,
    mul_zero, ite_self, sum_const_zero, zero_add]
  congr 1
  calc
    (∑ i : Fin 4, ∑ a : Fin (s i), if i = j then
      wilsonHopSign (G.direction (.inl ⟨i,a⟩)) * l i a j else 0) =
      ∑ a : Fin (s j), if j = j then wilsonHopSign (G.direction (.inl ⟨j,a⟩)) * l j a j else 0 := by
        apply Finset.sum_eq_single_of_mem j (mem_univ j)
        intro i _ hi
        simp [hi]
    _ = _ := by simp

end VisitGraph
end UV.WilsonCharge
