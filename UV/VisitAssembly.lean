import UV.VisitMatrix

/-! Assemble the block operator from the actual finite directed multigraph.
The individual Schatten assumptions are made before summing parallel arrows. -/
noncomputable section
namespace UV.VisitCycle
open Filter UV.ThermalPair.Duhamel
open scoped ComplexInnerProductSpace Topology
variable {V : Type*} {H : V → Type*} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
  {X : Type*} {l : Filter X} {o : X} {r : ℝ} {w : Budget V}

omit [∀ i, CompleteSpace (H i)] in
theorem Dyadic.weaken {i j : V} {A : X → H j →L[ℂ] H i} {p q : ℝ}
    (h : Dyadic l o p A) (le : q ≤ p) : Dyadic l o q A := by
  obtain ⟨k,C,m,hc,hm,sm,f⟩ := h
  refine ⟨k,C,m,hc,hm,sm,fun n => ?_⟩
  obtain ⟨F,mode,bd⟩ := f n
  exact ⟨F,mode,fun x => (bd x).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge (hm n).1 (hm n).2 le) hc)⟩

variable {E : Type*} [DecidableEq V] (src dst : E → V)
  (T : ∀ e, H (src e) →L[ℂ] H (dst e))

def place (e : E) : Table H := fun i j =>
  if a : dst e = i then if b : src e = j then a ▸ b ▸ T e else 0 else 0

omit [∀ i, CompleteSpace (H i)] in
theorem place_self (e : E) : place src dst T e (dst e) (src e) = T e := by
  simp [place]

omit [∀ i, CompleteSpace (H i)] in
theorem place_zero (e : E) (i j : V) (h : dst e ≠ i ∨ src e ≠ j) :
    place src dst T e i j = 0 := by
  unfold place
  split_ifs <;> tauto

variable [Fintype E]

def assemble : Table H := fun i j => ∑ e, place src dst T e i j

omit [∀ i, CompleteSpace (H i)] in
/-- Parallel entries add as operators, without replacing them by scalar
majorants. Only the norm estimate uses the triangle inequality. -/
theorem assembled_rows [Fintype V] :
    Rows (assemble src dst T) Finset.univ (∑ e, ‖T e‖) := by
  intro i
  apply (Finset.sum_le_sum (fun j _ => norm_sum_le Finset.univ (fun e => place src dst T e i j))).trans
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro e _
  rw [Finset.sum_eq_single_of_mem (src e) (Finset.mem_univ _) (fun j _ hj => by
    rw [place_zero src dst T e i j (Or.inr (Ne.symm hj)),norm_zero])]
  by_cases hi : dst e = i
  · subst i; rw [place_self]
  · rw [place_zero src dst T e i (src e) (Or.inl hi),norm_zero]
    exact norm_nonneg _

/-- Data derived from the original arrows, ready for arbitrary independent
finite sections or for the uncompressed table itself. -/
structure Ready (w : Budget V) (A : Table H) (r : ℝ) [Fintype V] : Prop where
  small : r < 1
  rows : Rows A Finset.univ r
  weight : ∀ i j, Dyadic (⊤ : Filter Unit) () (w.d i j) (fun _ => A i j)

omit [DecidableEq V] [∀ i, CompleteSpace (H i)] in
theorem Dyadic.change_parameter {i j : V} {T : H j →L[ℂ] H i} {p : ℝ}
    (h : Dyadic (⊤ : Filter Unit) () p (fun _ => T)) :
    Dyadic l o p (fun _ => T) := by
  obtain ⟨k,C,m,hc,hm,sm,f⟩ := h
  refine ⟨k,C,m,hc,hm,sm,fun n => ?_⟩
  obtain ⟨F,md,b⟩ := f n
  obtain ⟨I,fi,u,v,card,_,_,eq⟩ := md
  exact ⟨fun _ => F (),⟨I,fi,fun i _ => u i (),fun i _ => v i (),card,fun _ => tendsto_const_nhds,
    fun _ => tendsto_const_nhds,fun _ => eq ()⟩,fun _ => b ()⟩

theorem assembled_ready [Fintype V] (weight : E → ℝ) (nn : ∀ e, 0 ≤ weight e)
    (arrows : ∀ e, Schatten (weight e) (T e))
    (cycles : ∀ {n}, ∀ W : Word src dst n, W.SimpleCycle → 1 ≤ W.weight weight)
    (chart : (∑ e, ‖T e‖) < 1) :
    ∃ w : Budget V, Ready w (assemble src dst T) (∑ e, ‖T e‖) := by
  obtain ⟨b,hb⟩ := simple_cycles_budget src dst weight nn cycles
  refine ⟨b,chart,assembled_rows src dst T,fun i j => ?_⟩
  have single (e : E) : Dyadic (⊤ : Filter Unit) () (b.d i j) (fun _ => place src dst T e i j) := by
    by_cases h : dst e = i ∧ src e = j
    · obtain ⟨rfl,rfl⟩ := h
      simp only [place_self]
      have sm := (Finset.single_le_sum (f:=fun a => ‖T a‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ e)).trans chart.le
      exact Dyadic.weaken ((arrows e).dyadic (nn e) sm) (hb e)
    · simp only [place_zero src dst T e i j (not_and_or.mp h)]
      exact .zero
  suffices z : ∀ s : Finset E, Dyadic (⊤ : Filter Unit) () (b.d i j)
      (fun _ => ∑ e ∈ s, place src dst T e i j) from z _
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert e s h ih =>
    simp only [Finset.sum_insert h]
    exact (single e).add ih (b.nn _ _)

end UV.VisitCycle
