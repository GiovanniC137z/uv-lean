import UV.NextThermalPairOrderBudget
import UV.NextThermalPairCyclicChart
import Mathlib.Data.ZMod.Basic

noncomputable section
open Classical Real Finset UV.SectorPlane Filter
open scoped Topology RealInnerProductSpace
namespace UV.ThermalPair.Graph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
variable (G : MomentumNetwork V E) {T : Finset E} {N : V → ℕ}
  (M : MomentumMarks G (fun v => N v + 2))
  (x : (v : V) → Fin (N v + 2) → Transfer)

/-- Count independent loops without assuming Euler's formula. A single
extra group element at the root absorbs the total transfer. -/
def fluxEquiv (hT : G.IsSpanningTree T) (root : V) :
    ((E → ZMod 2) × ZMod 2) ≃ ((MomentumNetwork.Chords T → ZMod 2) × (V → ZMod 2)) where
  toFun z := (fun e => z.1 e.val, G.boundary univ z.1 + Pi.single root z.2)
  invFun y := (G.route T (y.2 - Pi.single root (∑ v, y.2 v)) y.1, ∑ v, y.2 v)
  left_inv z := by
    have h : ∑ v, (G.boundary univ z.1 + Pi.single root z.2 : V → ZMod 2) v = z.2 := by
      simp [sum_add_distrib,G.total_boundary,Pi.single_apply]
    simp only [h,add_sub_cancel_right,G.route_recovers hT]
  right_inv y := by
    have h : ∑ v, (y.2-Pi.single root (∑ w,y.2 w) : V → ZMod 2) v = 0 := by
      simp [sum_sub_distrib,Pi.single_apply]
    apply Prod.ext
    · funext e
      simp [MomentumNetwork.route,e.property]
    · exact (congrArg (· + Pi.single root (∑ w,y.2 w)) (G.route_conserved hT root _ h y.1)).trans
        (sub_add_cancel _ _)

theorem loop_count (hT : G.IsSpanningTree T) (root : V) :
    Fintype.card (MomentumNetwork.Chords T) + Fintype.card V = Fintype.card E + 1 := by
  have h := Fintype.card_congr (fluxEquiv G hT root)
  simp only [Fintype.card_prod,Fintype.card_fun,ZMod.card,←pow_add,←pow_succ] at h
  exact (Nat.pow_right_injective (by decide : 2 ≤ 2) h).symm

/-- Unreduced Feynman sum. Each charged line carries an oriented
half-integer label. Include the closing slot and impose its equality
with the initial slot as well as every local conservation equation. -/
@[ext] structure Flow where
  photon : E → Transfer
  line : (v : V) → Fin (N v + 2 + 1) → Transfer
  step : ∀ v i, line v (Fin.succ i) = line v (Fin.castSucc i) + M.impulse G photon x v i
  returns : ∀ v, line v (Fin.last _) = line v 0

omit [Fintype V] [DecidableEq E] in
theorem Flow.edge (f : Flow G M x) (v : V) (j : Fin (N v+2+1)) :
    f.line v j = f.line v 0 + M.translation G f.photon x v j := by
  induction j using Fin.induction with
  | zero => simp [MomentumMarks.translation,Fin.partialSum_zero]
  | succ j ih => rw [f.step,ih,M.translation_step,add_assoc]

omit [DecidableEq E] [Fintype V] in
theorem Flow.conserved (f : Flow G M x) :
    G.boundary univ f.photon = fun v => ∑ i, x v i := by
  funext v
  have h := Flow.edge G M x f v (Fin.last _)
  rw [f.returns] at h
  have h : 0 = M.translation G f.photon x v (Fin.last _) := add_left_cancel ((add_zero _).trans h)
  have hl : (List.ofFn (M.impulse G f.photon x v)).length ≤ N v+2 := by simp
  change 0 = ((List.ofFn (M.impulse G f.photon x v)).take (N v+2)).sum at h
  rw [List.take_of_length_le hl,List.sum_ofFn,M.total_impulse] at h
  exact (sub_eq_zero.mp h.symm).symm

def assignments (hT : G.IsSpanningTree T) (root : V) (hs : ∑ v, ∑ i, x v i = 0) :
    ((MomentumNetwork.Chords T → Transfer) × (V → Transfer)) ≃ Flow G M x where
  toFun z :=
    { photon := G.route T (fun v => ∑ i,x v i) z.1
      line := fun v i => z.2 v + M.translation G (G.route T (fun w => ∑ j,x w j) z.1) x v i
      step := fun v i => by rw [M.translation_step,add_assoc]
      returns := fun v => M.routed_return G hT root x hs z.1 v (z.2 v) }
  invFun f := (fun e => f.photon e.val, fun v => f.line v 0)
  left_inv z := by
    apply Prod.ext
    · funext e
      simp [MomentumNetwork.route,e.property]
    · funext v
      simp [MomentumMarks.translation,Fin.partialSum_zero]
  right_inv f := by
    have h : G.route T (fun v => ∑ i,x v i) (fun e => f.photon e.val) = f.photon := by
      rw [←Flow.conserved G M x f,G.route_recovers hT]
    have hh : (fun v i => f.line v 0 + M.translation G
        (G.route T (fun w => ∑ j,x w j) (fun e => f.photon e.val)) x v i) = f.line := by
      funext v i
      rw [h,←Flow.edge]
    exact Flow.ext h hh



def directed (b : Bool) (k : Transfer) : Transfer :=
  if b then (-k.1-1,-k.2) else k

theorem directed_relabel (b : Bool) (k s : Transfer) :
    directed b (k+s) =
      (if b then Relabel.signed (-s) true else Relabel.signed s false).apply k := by
  cases b
  · rfl
  · change (-(k.1+s.1)-1,-(k.2+s.2)) = (-k.1+(-s.1-1),-k.2+ -s.2)
    congr 1 <;> abel

variable (rev : (v : V) → Fin (N v+2) → Bool)

/-- Every uneliminated thermal and spatial line, including tree edges,
with its actual vertex labels and reversed half-odd Matsubara frequencies. -/
def Flow.product (t d r u m : ℝ) (f : Flow G M x) (rev : (v : V) → Fin (N v+2) → Bool) : ℂ :=
  ((∏ e, magneticLine t d r (f.photon e) : ℝ):ℂ) *
    ∏ v, ∏ i : Fin (N v+2), chargedLine t d u m (directed (rev v i) (f.line v i.castSucc))

theorem flow_product (hT : G.IsSpanningTree T) (root : V) (hs : ∑ v, ∑ i, x v i = 0)
    (t d r u m : ℝ) (z : (MomentumNetwork.Chords T → Transfer) × (V → Transfer)) :
    Flow.product G M x t d r u m (assignments G M x hT root hs z) rev =
      amplitude G T (fun v => ∑ i, x v i) (markedCycles G M T x rev) t d r u m z := by
  unfold Flow.product amplitude
  congr 1
  · rw [←Fintype.prod_subtype_mul_prod_subtype (fun e => e ∈ T)]
    congr 2
    · rw [Subsingleton.elim (Subtype.fintype fun e => e ∈ T) (Finset.Subtype.fintype T)]
      rfl
    apply prod_congr rfl
    intro e _
    change magneticLine t d r (G.route T (fun v => ∑ i,x v i) z.1 e.val) = _
    simp [MomentumNetwork.route,e.property]
  · apply prod_congr rfl
    intro v _
    simp only [assignments,Equiv.coe_fn_mk,directed_relabel]
    rw [Fin.prod_univ_succ,Fin.prod_univ_succ,←mul_assoc]
    rfl

/-- With one unamputated spacetime volume per vertex, one inverse
volume per internal propagator, and the overall delta removed, the
remaining factors are one inverse volume per independent circulation. -/
theorem four_volume (hT : G.IsSpanningTree T) (root : V) (n : ℕ) {B : ℝ} (hb : 0 < B) :
    B^n * (B⁻¹)^(n+Fintype.card E) / B =
      (B⁻¹)^(Fintype.card (MomentumNetwork.Chords T)+Fintype.card V) := by
  rw [loop_count G hT root,pow_add,pow_succ,inv_pow]
  field_simp

end UV.ThermalPair.Graph
