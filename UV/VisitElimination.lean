import UV.VisitRouteBudget
import UV.VisitInverse

/-! Schur elimination in a heterogeneous finite family of complex Hilbert
spaces. A single row bound is preserved exactly. In particular no extra
contraction hypothesis is required at a later pivot. -/
noncomputable section
namespace UV.VisitCycle
open Filter UV.ThermalPair.Duhamel
open scoped ComplexInnerProductSpace Topology
variable {V : Type*} {H : V → Type*} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
  {X : Type*} {l : Filter X} {o : X} {r : ℝ} {w : Budget V}

abbrev Table (H : V → Type*) [∀ i, NormedAddCommGroup (H i)]
    [∀ i, InnerProductSpace ℂ (H i)] := ∀ i j, H j →L[ℂ] H i

/-- Remove slot v. Entries in removed rows and columns are no longer read. -/
def step (A : Table H) (v : V) : Table H := fun i j =>
  A i j + (A i v).comp ((solve (A v v)).comp (A v j))

/-- The active columns contribute at most r to each row. -/
def Rows (A : Table H) (S : Finset V) (r : ℝ) : Prop :=
  ∀ i, ∑ j ∈ S, ‖A i j‖ ≤ r

variable [DecidableEq V] {v : V} {S : Finset V} {A : Table H}

omit [DecidableEq V] [∀ i, CompleteSpace (H i)] in
theorem Rows.entry (h : Rows A S r) (hv : v ∈ S) (i : V) : ‖A i v‖ ≤ r :=
  (Finset.single_le_sum (f:=fun j => ‖A i j‖) (fun _ _ => norm_nonneg _) hv).trans (h i)

omit [∀ i, CompleteSpace (H i)] in
theorem Rows.rest (h : Rows A (insert v S) r) (hv : v ∉ S) (i : V) :
    ‖A i v‖ + ∑ j ∈ S, ‖A i j‖ ≤ r := by simpa only [Finset.sum_insert hv] using h i

theorem Rows.step (h : Rows A (insert v S) r) (hv : v ∉ S) (small : r < 1) :
    Rows (VisitCycle.step A v) S r := by
  have p := (h.entry (Finset.mem_insert_self ..) v).trans_lt small
  have e : ‖solve (A v v)‖ * ∑ j ∈ S, ‖A v j‖ ≤ 1 := by
    have b := h.rest hv v
    have t : 0 < 1-‖A v v‖ := sub_pos.mpr p
    calc
      _ ≤ (1-‖A v v‖)⁻¹ * ∑ j ∈ S, ‖A v j‖ :=
        mul_le_mul_of_nonneg_right (solve_bound p le_rfl) (by positivity)
      _ ≤ 1 := by rw [inv_mul_le_iff₀ t]; linarith
  intro i
  calc
    _ ≤ ∑ j ∈ S, (‖A i j‖ + ‖A i v‖ * (‖solve (A v v)‖ * ‖A v j‖)) :=
      by
        apply Finset.sum_le_sum
        intro j _
        unfold VisitCycle.step
        apply (norm_add_le ..).trans
        exact add_le_add le_rfl (((A i v).opNorm_comp_le _).trans
          (mul_le_mul_of_nonneg_left ((solve (A v v)).opNorm_comp_le _) (norm_nonneg _)))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,add_comm]
      exact (add_le_add (mul_le_of_le_one_right (norm_nonneg (A i v)) e) le_rfl).trans (h.rest hv i)

/-- Joint analytic conditions on a table, for the full point and all cutoffs. -/
structure Stable (l : Filter X) (o : X) (w : Budget V) (A : X → Table H)
    (S : Finset V) (r : ℝ) : Prop where
  small : r < 1
  rows : ∀ x, Rows (A x) S r
  strong : ∀ i j, StrongPair l o (fun x => A x i j)
  weight : ∀ i j, Dyadic l o (w.d i j) (fun x => A x i j)

variable {B : X → Table H}

/-- Each occurrence of a pivot inverse is bounded (weight zero). The two
off-diagonal weights add, even when the associated arrows do not commute. -/
theorem Stable.step (a : Stable l o w B (insert v S) r) (hv : v ∉ S) :
    Stable l o w (fun x => VisitCycle.step (B x) v) S r := by
  have c (x : X) := (a.rows x).entry (Finset.mem_insert_self ..) v
  have s := (a.strong v v).solve a.small c
  have b : Dyadic l o 0 (fun x => solve (B x v v)) :=
    .bounded (inv_nonneg.mpr (sub_nonneg.mpr a.small.le)) fun x => solve_bound a.small (c x)
  refine ⟨a.small,fun x => (a.rows x).step hv a.small,?_,?_⟩
  · intro i j
    exact (a.strong i j).add ((a.strong i v).comp (s.comp (a.strong v j)))
  · intro i j
    have mid := b.comp (a.weight v j) s (a.strong v j) le_rfl (w.nn v j) (zero_add _).symm.le
    exact (a.weight i j).add ((a.weight i v).comp mid (a.strong i v) (s.comp (a.strong v j))
      (w.nn i v) (w.nn v j) (w.triangle i v j)) (w.nn i j)

variable {I : V → Type*} (b : ∀ i, HilbertBasis (I i) ℂ (H i))

/-- Ordered product of the successive ordinary determinants. -/
def charge (A : Table H) : List V → ℂ
  | [] => 1
  | v :: rest => pivotDet (b v) (A v v) * charge (step A v) rest

/-- At each step, the inverse exists and the trace-class perturbation
has the stated nonzero determinant as a finite-section limit. -/
def AllOrdinary (A : Table H) : List V → Prop
  | [] => True
  | v :: rest => OrdinaryPivot (b v) (A v v) ∧ AllOrdinary (step A v) rest

theorem Stable.eliminate (order : List V) (nd : order.Nodup)
    (a : Stable l o w B order.toFinset r) :
    (∀ x, AllOrdinary b (B x) order ∧ charge b (B x) order ≠ 0) ∧
    Tendsto (fun x => charge b (B x) order) l (𝓝 (charge b (B o) order)) := by
  induction order generalizing B with
  | nil => exact ⟨fun _ => ⟨trivial,one_ne_zero⟩,tendsto_const_nhds⟩
  | cons v rest ih =>
    rw [List.nodup_cons] at nd
    rw [List.toFinset_cons] at a
    obtain ⟨p,t⟩ := ih nd.2 (a.step (by simpa using nd.1))
    have h := a.weight v v
    rw [w.diag] at h
    have bound (x) := (a.rows x).entry (Finset.mem_insert_self ..) v
    refine ⟨fun x => ?_,(h.pivot_limit (a.strong v v) (b v) a.small bound).mul t⟩
    have q := h.ordinary (b v) a.small bound x
    exact ⟨⟨q,(p x).1⟩,mul_ne_zero q.2.2.1 (p x).2⟩

end UV.VisitCycle
