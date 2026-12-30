import UV.VisitCycleWordWeight
import Mathlib.Algebra.BigOperators.Fin

/-! A truncated nonempty-path distance. Unlike the ordinary shortest-path
distance, its diagonal is one, because the zero-length path is excluded. -/
noncomputable section
namespace UV.VisitCycle

variable {V E : Type*}

/-- A map from a column j to a row i earns at least d i j in Schatten weight. -/
structure Budget (V : Type*) where
  d : V → V → ℝ
  nn : ∀ i j, 0 ≤ d i j
  diag : ∀ i, d i i = 1
  triangle : ∀ i k j, d i j ≤ d i k + d k j

/-- A nonempty directed path with its exact total weight. -/
inductive Route (src dst : E → V) (w : E → ℝ) : V → V → ℝ → Prop
  | single (e : E) : Route src dst w (src e) (dst e) (w e)
  | more (e : E) {j t} : Route src dst w (dst e) j t → Route src dst w (src e) j (w e + t)

variable {src dst : E → V} {w : E → ℝ} {u v t : ℝ} {i j k : V}

theorem Route.nonneg (h : Route src dst w i j t) (hw : ∀ e, 0 ≤ w e) : 0 ≤ t := by
  induction h with
  | single e => exact hw _
  | more e _ ih => exact add_nonneg (hw e) ih

theorem Route.join (h : Route src dst w i k u) (g : Route src dst w k j v) :
    Route src dst w i j (u+v) := by
  induction h with
  | single e => exact .more e g
  | more e _ ih => rw [add_assoc]; exact .more e (ih g)

/-- Bridge to the independent finite-word extraction theorem. -/
theorem Route.word (h : Route src dst w i j t) :
    ∃ n, ∃ W : Word src dst n, 0 < n ∧ W.vertex 0 = i ∧ W.vertex (Fin.last n) = j ∧
      W.weight w = t := by
  induction h with
  | single e =>
    let W : Word src dst 1 :=
      ⟨![src e,dst e],fun _ => e,fun q => by fin_cases q; rfl,fun q => by fin_cases q; rfl⟩
    exact ⟨1,W,by decide,rfl,rfl,by simp [W,Word.weight]⟩
  | @more e j t h ih =>
    obtain ⟨n,W,_,start,stop,ws⟩ := ih
    let W' : Word src dst (n+1) := {
      vertex := Fin.cons (src e) W.vertex
      edge := Fin.cons e W.edge
      starts := by
        intro q
        cases q using Fin.cases with
        | zero => simp
        | succ q => simpa [Fin.castSucc_succ] using W.starts q
      ends := by
        intro q
        cases q using Fin.cases with
        | zero => simpa using start.symm
        | succ q => simpa using W.ends q
    }
    refine ⟨n+1,W',Nat.succ_pos _,by simp [W'],?_,?_⟩
    · change W'.vertex (Fin.last n).succ = _
      simpa [W'] using stop
    · simp only [Word.weight,W',Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
      exact congrArg (w e + ·) ws

/-- Truncate at one, including when no route exists. -/
def credit (src dst : E → V) (w : E → ℝ) (i j : V) : ℝ :=
  sInf {s : ℝ | s = 1 ∨ Route src dst w j i s}

private theorem lower {a : ℝ} (ha : a ≤ 1)
    (h : ∀ {t}, Route src dst w j i t → a ≤ t) : a ≤ credit src dst w i j :=
  le_csInf ⟨1,Or.inl rfl⟩ (by rintro _ (rfl|p); exact ha; exact h p)

private theorem upper (hw : ∀ e, 0 ≤ w e) (h : t = 1 ∨ Route src dst w j i t) :
    credit src dst w i j ≤ t := by
  refine csInf_le ⟨0,?_⟩ h
  rintro s (rfl|p)
  · exact zero_le_one
  · exact p.nonneg hw

theorem simple_cycles_budget [Fintype V] (src dst : E → V) (w : E → ℝ)
    (hw : ∀ e, 0 ≤ w e)
    (cycles : ∀ {n}, ∀ W : Word src dst n, W.SimpleCycle → 1 ≤ W.weight w) :
    ∃ b : Budget V, ∀ e, b.d (dst e) (src e) ≤ w e := by
  let d := credit src dst w
  have nn (i j) : 0 ≤ d i j := lower zero_le_one fun p => p.nonneg hw
  have high (i j) : d i j ≤ 1 := upper hw (.inl rfl)
  refine ⟨⟨d,nn,?_,?_⟩,fun e => upper hw (.inr (.single e))⟩
  · intro i
    refine le_antisymm (high _ _) (lower le_rfl ?_)
    intro t h
    obtain ⟨n,W,pos,first,last,rfl⟩ := h.word
    exact W.weight_ge_one w hw cycles (.inr ⟨pos,first.trans last.symm⟩)
  · intro i k j
    apply sub_le_iff_le_add.mp
    refine lower (sub_le_self _ (nn _ _) |>.trans (high _ _)) ?_
    intro s p
    rw [sub_le_iff_le_add,add_comm]
    apply sub_le_iff_le_add.mp
    refine lower (sub_le_self _ (p.nonneg hw) |>.trans (high _ _)) ?_
    intro t q
    rw [sub_le_iff_le_add]
    exact upper hw (.inr (q.join p))

end UV.VisitCycle
