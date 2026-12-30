import UV.VisitAssembly

/-! Compress all slots before the first Schur step. Cutoffs may rotate,
change rank or have unrelated rates in distinct slots. -/
noncomputable section
namespace UV.VisitCycle
open Filter UV.ThermalPair.Duhamel
open scoped ComplexInnerProductSpace Topology
variable {V : Type*} {H : V → Type*} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
  {X : Type*} {l : Filter X} {o : X} {r : ℝ} {w : Budget V}

variable {Y : Type*} {A : Table H}

/-- Compress both ends of each arrow. -/
def cut (S : ∀ i, SectionSpace (H i)) (A : Table H) : Table H :=
  fun i j => (S i).P.comp ((A i j).comp (S j).P)

def family (S : X → ∀ i, SectionSpace (H i)) (A : Table H) (x : Option X) : Table H :=
  fun i j => (SectionSpace.full (fun t => S t i) x).comp
    ((A i j).comp (SectionSpace.full (fun t => S t j) x))

def Exhausts (l : Filter X) (S : X → ∀ i, SectionSpace (H i)) : Prop :=
  ∀ i y, Tendsto (fun x => (S x i).P y) l (𝓝 y)

omit [∀ i, CompleteSpace (H i)] in
theorem cut_supported (S : ∀ i, SectionSpace (H i)) (A : Table H) : Supported S (cut S A) := by
  intro i j y
  simp only [cut,ContinuousLinearMap.comp_apply,SectionSpace.idem]

omit [∀ i, CompleteSpace (H i)] in
theorem family_rows {s : Finset V} (a : Rows A s r)
    (S : X → ∀ i, SectionSpace (H i)) (x : Option X) : Rows (family S A x) s r := by
  intro i
  apply le_trans _ (a i)
  apply Finset.sum_le_sum
  intro j _
  let P (i) := SectionSpace.full (fun t => S t i) x
  have h (i) : ‖P i‖ ≤ 1 := SectionSpace.full_norm _ _
  calc
    _ ≤ ‖P i‖ * ‖(A i j).comp (P j)‖ := (P i).opNorm_comp_le _
    _ ≤ ‖(A i j).comp (P j)‖ := mul_le_of_le_one_left (norm_nonneg _) (h i)
    _ ≤ _ := ((A i j).opNorm_comp_le _).trans (mul_le_of_le_one_right (norm_nonneg _) (h j))

variable [Fintype V] {S : X → ∀ i, SectionSpace (H i)}

theorem Ready.family (a : Ready w A r) (h : Exhausts l S) :
    Stable (l.map some) none w (VisitCycle.family S A) Finset.univ r := by
  let P (i) := SectionSpace.full (fun t => S t i)
  have s (i) : StrongPair (l.map some) none (P i) := SectionSpace.full_strong _ (h i)
  have d (i) : Dyadic (l.map some) none 0 (P i) :=
    Dyadic.bounded zero_le_one (SectionSpace.full_norm _)
  refine ⟨a.small,family_rows a.rows S,fun i j =>
    (s i).comp ((StrongPair.const (A i j)).comp (s j)),?_⟩
  intro i j
  have e := (a.weight i j).change_parameter (l:=l.map some) (o:=none)
  have left := StrongPair.const (l:=l.map some) (o:=none) (A i j)
  have f := e.comp (d j) left (s j) (w.nn _ _) le_rfl (add_zero _).symm.le
  exact (d i).comp f (s i) (left.comp (s j)) le_rfl (w.nn _ _) (zero_add _).symm.le

/-- A cofinal system exists on every Hilbert family, separable or not. -/
def spans (s : ∀ i, Finset (H i)) (i : V) : SectionSpace (H i) :=
  ⟨Submodule.span ℂ (s i : Set (H i)),Module.Finite.span_of_finite _ (s i).finite_toSet⟩

omit [Fintype V] [∀ i, CompleteSpace (H i)] in
theorem spans_exhaust : Exhausts atTop (spans (H:=H)) := by
  classical
  intro i y
  let a : ∀ j, Finset (H j) := fun j => if h : i = j then {h ▸ y} else ∅
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop a] with s le
  apply Eq.symm
  apply SectionSpace.fix
  exact Submodule.subset_span (show y ∈ s i from le i (by simp [a]))

variable [DecidableEq V] {I : V → Type*} (b : ∀ i, HilbertBasis (I i) ℂ (H i))

/-- A full order uses each slot exactly once. -/
def FullOrder (s : List V) : Prop := s.Nodup ∧ s.toFinset = Finset.univ

/-- Raw finite-section weight before elimination. -/
def bare (A : Table H) (S : ∀ i, SectionSpace (H i)) :=
  (system S (cut S A) Finset.univ).det

theorem Ready.limit (a : Ready w A r) (h : Exhausts l S)
    (s : List V) (hs : FullOrder s) :
    (AllOrdinary b A s ∧ charge b A s ≠ 0) ∧
    (∀ x, AllOrdinary b (cut (S x) A) s ∧ bare A (S x) = charge b (cut (S x) A) s) ∧
    Tendsto (fun x => bare A (S x)) l (𝓝 (charge b A s)) := by
  have f := a.family h
  have t : Stable (l.map some) none w (VisitCycle.family S A) s.toFinset r := hs.2.symm ▸ f
  obtain ⟨p,conv⟩ := t.eliminate b s hs.1
  have e (x) : bare A (S x) = charge b (cut (S x) A) s := by
    have rows : Rows (cut (S x) A) s.toFinset r := t.rows (some x)
    simpa only [hs.2,bare] using (cut_supported (S x) A).determinant b s hs.1 a.small rows
  have full : VisitCycle.family S A none = A := by
    funext i j; ext y; rfl
  refine ⟨full ▸ p none,fun x => ⟨(p (some x)).1,e x⟩,?_⟩
  rw [full,tendsto_map'_iff] at conv
  exact conv.congr fun x => (e x).symm

/-- Elimination order and the complete bases used in the trace-log series
can change simultaneously. The common limit is the unsubtracted determinant. -/
theorem Ready.independent {J : V → Type*} (a : Ready w A r) (s : List V)
    (hs : FullOrder s) (c : ∀ i, HilbertBasis (J i) ℂ (H i)) (t : List V)
    (ht : FullOrder t) : charge b A s = charge c A t := by
  classical
  exact tendsto_nhds_unique (a.limit b spans_exhaust s hs).2.2 (a.limit c spans_exhaust t ht).2.2

end UV.VisitCycle
