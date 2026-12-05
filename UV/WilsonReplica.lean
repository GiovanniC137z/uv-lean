import UV.ContinueWilsonWickTwoPoint
import UV.ContinueWilsonPolygonVariations
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Independent Gaussian replicas select the connected diagrams in the
logarithm of the Wilson partition. Colors label independent copies of
the photon field. Only equal-color ends of a Wick contraction survive. -/
noncomputable section
namespace UV.WilsonReplica
open SimpleGraph Filter
open scoped Topology BigOperators Classical

variable {V E : Type*} [Fintype V] (s t : E → V)
abbrev graph := wilsonEdgeGraph s t

private instance : Finite (graph s t).ConnectedComponent :=
  Finite.of_surjective _ (fun c => c.exists_rep)

omit [Fintype V] in
private theorem along_edge (e : E) : (graph s t).Reachable (s e) (t e) := by
  by_cases h : s e = t e
  · rw [h]
  · exact Adj.reachable (G:=graph s t) ⟨h,e,Or.inl ⟨rfl,rfl⟩⟩

/-- An assignment of independent photon copies survives the product of
covariances precisely when it is constant on each connected component. -/
def survivingColors (q : ℕ) :
    {f : V → Fin q // ∀ e, f (s e) = f (t e)} ≃ ((graph s t).ConnectedComponent → Fin q) where
  toFun f := ConnectedComponent.lift f.val fun u v p hp => by
    clear hp
    induction p with
    | nil => rfl
    | cons h _ ih =>
      obtain ⟨_,j,hj⟩ := h
      rcases hj with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact (f.property j).trans ih
      · exact (f.property j).symm.trans ih
  invFun c := ⟨fun v => c ((graph s t).connectedComponentMk v),
    fun e => congrArg c (ConnectedComponent.sound (along_edge s t e))⟩
  left_inv _ := rfl
  right_inv c := by ext x; exact ConnectedComponent.ind (fun _ => rfl) x

theorem replica_count (q : ℕ) :
    Nat.card {f : V → Fin q // ∀ e, f (s e) = f (t e)} =
      q ^ Nat.card (graph s t).ConnectedComponent := by
  classical
  rw [Nat.card_congr (survivingColors s t q), Nat.card_fun, Nat.card_fin]

/-- Multiplying independent-replica Maxwell covariances along the
actual list of paired ends and summing the color of each vertex gives
one free replica choice per connected component. -/
theorem colored_wick_product [Fintype E] (q : ℕ) (w : E → ℂ) :
    (∑ f : V → Fin q, ∏ e, (if f (s e) = f (t e) then w e else 0)) =
      (q : ℂ) ^ Nat.card (graph s t).ConnectedComponent * ∏ e, w e := by
  classical
  simp_rw [Fintype.prod_ite_zero]
  let p := fun f : V → Fin q => ∀ e, f (s e) = f (t e)
  have h : (∑ f : V → Fin q, if p f then ∏ e, w e else 0) =
      (Fintype.card {f : V → Fin q // p f} : ℂ) * ∏ e, w e := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Fintype.card_subtype]
  rw [h, ← Nat.card_eq_fintype_card, show Nat.card {f : V → Fin q // p f} = _ from replica_count s t q]
  push_cast
  rfl



private theorem component_one [Nonempty V] :
    Nat.card (graph s t).ConnectedComponent = 1 ↔ (graph s t).Connected := by
  classical
  letI := Fintype.ofFinite (graph s t).ConnectedComponent
  rw [Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]
  constructor
  · rintro ⟨c,h⟩
    exact ⟨fun x y => ConnectedComponent.exact ((h _).trans (h _).symm)⟩
  · intro h
    letI := h.preconnected.subsingleton_connectedComponent
    exact ⟨(graph s t).connectedComponentMk (Classical.arbitrary V), fun _ => Subsingleton.elim _ _⟩

/-- The linear coefficient in the number of replicas removes all
disconnected contractions, including for multigraphs and self-sewings. -/
theorem replica_connected [Nonempty V] (w : ℂ) :
    deriv (fun z : ℂ => z^(Nat.card (graph s t).ConnectedComponent) * w) 0 =
      (if (graph s t).Connected then w else 0) := by
  classical
  let n := Nat.card (graph s t).ConnectedComponent
  change deriv (fun z : ℂ => z^n*w) 0 = _
  rw [((hasDerivAt_pow n (0:ℂ)).mul_const w).deriv]
  by_cases h : (graph s t).Connected
  · rw [if_pos h, show n=1 from (component_one s t).mpr h]
    norm_num
  · rw [if_neg h]
    have hn : n ≠ 1 := fun a => h ((component_one s t).mp a)
    cases hn0 : n with
    | zero => simp
    | succ n => cases n with
      | zero => exact (hn hn0).elim
      | succ n => simp

/-- Expanding an independent replica of a normalized source near one
gives the ordinary logarithm as its linear coefficient. -/
theorem log_from_replicas {Z : ℝ} (hZ : 0 < Z) :
    HasDerivAt (fun z : ℝ => Z^z) (Real.log Z) 0 := by
  simpa [Real.rpow_def_of_pos hZ] using ((hasDerivAt_id (0:ℝ)).const_mul (Real.log Z)).exp

end UV.WilsonReplica
