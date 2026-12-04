import UV.WilsonFiniteSourceGraph

/-! Exact Fourier summation coordinates of the charged determinant. A
conserved graph has one freely summed label for each closed cycle and
no free label on an open path with prescribed endpoints. -/

noncomputable section
namespace UV.WilsonCharge.VisitGraph

open Classical Finset UV.FurtherCurvatureShell

variable {n x t o : ℕ} {s : Fin 4 → ℕ} {r : Fin t → ℕ} {c : Fin o → ℕ}
variable (G : VisitGraph n x t o s r c)

structure Modes (s : Fin 4 → ℕ) (r : Fin t → ℕ) (c : Fin o → ℕ) where
  short : (j : Fin 4) → Fin (s j) → TorusMode
  long : (i : Fin t) → Fin (r i + 2) → TorusMode
  path : (i : Fin o) → Fin (c i + 1) → TorusMode

def Allowed (p : Fin n → TorusMode) (m : Modes s r c) : Prop :=
  (∀ a : (j : Fin 4) × Fin (s j), G.transfer p (.inl a) = 0) ∧
    (∀ i, cycleTransfers (G.longTransfer p i) (m.long i)) ∧
    ∀ i, chainTransfers (G.openTransfer p i) (m.path i) ∧ m.path i 0 = G.firstMode i ∧
      m.path i (Fin.last (c i)) = G.lastMode i

def fromLoops (p : Fin n → TorusMode) (k : Fin t → TorusMode)
    (l : (j : Fin 4) → Fin (s j) → TorusMode) : Modes s r c where
  short := l
  long i a := k i + G.longShift p i a
  path := G.openMode p

theorem raw_modes_iff (p : Fin n → TorusMode) (m : Modes s r c) :
    G.Allowed p m ↔ G.Conserved p ∧ m = G.fromLoops p (fun i => m.long i 0) m.short := by
  constructor
  · rintro ⟨hshort,hlong,hopen⟩
    have chains (i : Fin o) : m.path i = G.openMode p i := by
      let e := chainRoutingEquiv (G.openTransfer p i)
      have eq := congrArg Subtype.val (e.apply_symm_apply ⟨m.path i,(hopen i).1⟩)
      change routedChain _ (m.path i 0) = m.path i at eq
      rw [(hopen i).2.1] at eq
      exact eq.symm
    refine ⟨⟨hshort,fun i => ((G.unique_long_modes p i (m.long i)).mp (hlong i)).1,fun i => ?_⟩, ?_⟩
    · exact (congrFun (chains i) (Fin.last (c i))).symm.trans (hopen i).2.2
    · have long := funext fun i => ((G.unique_long_modes p i (m.long i)).mp (hlong i)).2
      cases m
      congr
      exact funext chains
  · rintro ⟨ok,eq⟩
    rcases ok with ⟨sh,lg,op⟩
    refine ⟨sh,fun i => (G.unique_long_modes p i (m.long i)).mpr ⟨lg i, congrArg (fun d => d.long i) eq⟩,?_⟩
    intro i
    have path : m.path i = G.openMode p i := congrArg (fun d => d.path i) eq
    rw [path]
    exact ⟨((chainRoutingEquiv (G.openTransfer p i)) (G.firstMode i)).property,
      by simp [openMode, routedChain], op i⟩

/-- Bijection for the full constrained charged Fourier sum. Any bounded
cutoff on the unreduced words can be pulled back along this map. -/
def momentumEquiv (p : Fin n → TorusMode) (ok : G.Conserved p) :
    ((Fin t → TorusMode) × ((j : Fin 4) → Fin (s j) → TorusMode)) ≃
      {m : Modes s r c // G.Allowed p m} where
  toFun v := ⟨G.fromLoops p v.1 v.2, (G.raw_modes_iff p _).mpr ⟨ok, by
    simp only [fromLoops, longShift, Fin.partialSum_zero, neg_zero, add_zero]⟩⟩
  invFun m := (fun i => m.val.long i 0, m.val.short)
  left_inv v := by simp [fromLoops, longShift]
  right_inv m := Subtype.ext ((G.raw_modes_iff p _).mp m.property).2.symm

end UV.WilsonCharge.VisitGraph
