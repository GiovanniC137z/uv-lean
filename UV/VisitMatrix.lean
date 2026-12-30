import UV.VisitProjection
import UV.VisitElimination

/-! Actual finite matrices of the family. Keep the ambient coordinate set
fixed during elimination and replace the inactive columns by identity
columns. This avoids even a choice of signs for block permutations. -/
noncomputable section
namespace UV.VisitCycle
open Filter UV.ThermalPair.Duhamel
open scoped ComplexInnerProductSpace Topology
variable {V : Type*} {H : V → Type*} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
  {X : Type*} {l : Filter X} {o : X} {r : ℝ} {w : Budget V}

variable [Fintype V] [DecidableEq V] (S : ∀ i, SectionSpace (H i))

abbrev Coords := Σ i, (S i).Idx

/-- Each block ignores the complement of the source cutoff. -/
def Supported (A : Table H) : Prop := ∀ i j y, A i j ((S j).P y) = A i j y

/-- All rows of one column-block. -/
def col (A : Table H) (v : V) : Matrix (Coords S) (S v).Idx ℂ :=
  fun q j => ⟪(S q.1).e q.2,A q.1 v ((S v).e j)⟫

/-- Select the rows for one slot, with the canonical embedding into the
joint system of coordinates. -/
def select (v : V) : Matrix (S v).Idx (Coords S) ℂ :=
  fun i j => (1 : Matrix (Coords S) (Coords S) ℂ) ⟨v,i⟩ j

def system (A : Table H) (s : Finset V) : Matrix (Coords S) (Coords S) ℂ :=
  1 - ∑ j ∈ s, col S A j * select S j

variable {S} {A : Table H} {v : V}

omit [Fintype V] [DecidableEq V] [∀ i, CompleteSpace (H i)] in
theorem Supported.step (h : Supported S A) (v : V) : Supported S (VisitCycle.step A v) := by
  intro i j y
  simp only [VisitCycle.step,ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,h i j,h v j]

omit [∀ i, CompleteSpace (H i)] in
theorem select_apply {J : Type*} (v : V) (M : Matrix (Coords S) J ℂ) (i j) :
    (select S v * M) i j = M ⟨v,i⟩ j := by
  exact congrArg (fun B : Matrix (Coords S) J ℂ => B ⟨v,i⟩ j) (Matrix.one_mul M)

omit [∀ i, CompleteSpace (H i)] in
theorem select_col (A : Table H) (v : V) :
    select S v * col S A v = (S v).coordinates (A v v) := by
  ext i j
  rw [select_apply]
  rfl

theorem Supported.restore (h : Supported S A) (small : ‖A v v‖ < 1) (j : V) :
    (1 - col S A v * select S v) * col S (VisitCycle.step A v) j = col S A j := by
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc]
  ext q k
  let i := q.1
  let y := (S j).e k
  let z := solve (A v v) (A v j y)
  have w : VisitCycle.step A v v j y = z := by
    change A v j y + A v v z = z
    exact (eq_sub_iff_add_eq.mp (solve_right small (A v j y)).symm)
  rw [Matrix.sub_apply,Matrix.mul_apply]
  simp only [select_apply,col]
  have c : ∑ m, ⟪(S i).e q.2,A i v ((S v).e m)⟫ * ⟪(S v).e m,VisitCycle.step A v v j y⟫ =
      ⟪(S i).e q.2,A i v z⟫ := by
    rw [w]
    conv => rhs; rw [←h i v z,SectionSpace.expand,map_sum,inner_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [map_smul,inner_smul_right,mul_comm]
  change ⟪(S i).e q.2,VisitCycle.step A v i j y⟫ - _ = ⟪(S i).e q.2,A i j y⟫
  rw [c]
  change ⟪(S i).e q.2,A i j y + A i v z⟫ - _ = _
  rw [inner_add_right,add_sub_cancel_right]

theorem Supported.factor (h : Supported S A) (small : ‖A v v‖ < 1)
    (s : Finset V) (hv : v ∉ s) :
    system S A (insert v s) = (1 - col S A v * select S v) * system S (VisitCycle.step A v) s := by
  unfold system
  rw [Finset.sum_insert hv,sub_add_eq_sub_sub,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [←Matrix.mul_assoc,h.restore small]

/-- Finite Berezin elimination, including all slots with no external source. -/
theorem Supported.determinant {I : V → Type*} (h : Supported S A)
    (b : ∀ i, HilbertBasis (I i) ℂ (H i))
    (s : List V) (nd : s.Nodup) (small : r < 1) (rows : Rows A s.toFinset r) :
    (system S A s.toFinset).det = charge b A s := by
  induction s generalizing A with
  | nil => simp [system,charge]
  | cons v t ih =>
    rw [List.nodup_cons] at nd
    rw [List.toFinset_cons] at rows ⊢
    have hv : v ∉ t.toFinset := by simpa using nd.1
    have chart := (rows.entry (Finset.mem_insert_self ..) v).trans_lt small
    rw [h.factor chart _ hv,Matrix.det_mul,Matrix.det_one_sub_mul_comm,select_col,
      ih (h.step v) nd.2 (rows.step hv small),charge,(S v).pivot (b v) chart (h v v)]

end UV.VisitCycle
