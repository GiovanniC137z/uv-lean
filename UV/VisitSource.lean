import UV.VisitOpenInverse

/-! Endpoint source test. A rank-one mark of amplitude z in the finite
determinant extracts exactly the charged two-point cofactor. Its normalized
coefficient has a common cutoff limit with every closed determinant. -/
noncomputable section
namespace UV.VisitCycle
open Filter UV.ThermalPair.Duhamel
open scoped ComplexInnerProductSpace Topology
variable {V : Type*} {H : V → Type*} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
  {X : Type*} {l : Filter X} {o : X} {r : ℝ} {w : Budget V}

variable [Fintype V] [DecidableEq V] (S : ∀ i, SectionSpace (H i))
variable (A : Table H) (u : ∀ i,H i) (f : ∀ i,H i →L[ℂ] ℂ)

def startCol : Matrix (Coords S) (Fin 1) ℂ := fun q _ => ⟪(S q.1).e q.2,u q.1⟫
def endRow : Matrix (Fin 1) (Coords S) ℂ := fun _ q => f q.1 ((S q.1).e q.2)

/-- Determinant with the original source factors on the two sides of a
single exterior insertion. The original charged determinant is at z=0. -/
def marked (z : ℂ) : ℂ :=
  (system S (cut S A) Finset.univ + startCol S u * (z • endRow S f)).det

/-- Difference of two ordinary determinants divided by the unmarked one.
The exact affine identity below justifies extraction at z=1. -/
def twoPoint : ℂ := (marked S A u f 1 - bare A S) / bare A S

def readout (y : ∀ i,H i) : ℂ := ∑ i, f i (y i)

omit [DecidableEq V] [∀ i, CompleteSpace (H i)] in
theorem readout_matrix (y : ∀ i,H i) :
    (endRow S f * startCol S y) 0 0 = readout f (fun i => (S i).P (y i)) := by
  rw [Matrix.mul_apply,Fintype.sum_sigma]
  simp only [endRow,startCol,readout,SectionSpace.expand,map_sum,map_smul,smul_eq_mul,mul_comm]

omit [∀ i, CompleteSpace (H i)] in
theorem system_action {B : Table H} (h : Supported S B) (y : ∀ i,H i) :
    system S B Finset.univ * startCol S y = startCol S (y - joint B y) := by
  rw [system,Matrix.sub_mul,Matrix.one_mul,Matrix.sum_mul]
  ext q k
  rw [Matrix.sub_apply,Matrix.sum_apply]
  simp only [startCol,Pi.sub_apply,joint_apply,inner_sub_right,inner_sum]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  simp only [select_apply,startCol,col]
  conv => rhs; rw [←h q.1 j (y j),SectionSpace.expand,map_sum,inner_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,inner_smul_right,mul_comm]

theorem marked_affine (small : ‖joint (cut S A)‖ < 1) (z : ℂ) :
    marked S A u f z = bare A S *
      (1 + z * readout f (fun i => (S i).P (green (cut S A) u i))) := by
  let M := system S (cut S A) Finset.univ
  let y := green (cut S A) u
  have h : M * startCol S y = startCol S u := by
    rw [show M = _ from rfl,system_action S (cut_supported S A),green_right small]
  have fac : M + startCol S u * (z • endRow S f) =
      M * (1 + startCol S y * (z • endRow S f)) := by
    rw [Matrix.mul_add,Matrix.mul_one,←Matrix.mul_assoc,h]
  change (M + startCol S u * (z • endRow S f)).det = _
  rw [fac,Matrix.det_mul,Matrix.det_one_add_mul_comm,Matrix.det_fin_one,
    Matrix.add_apply,Matrix.one_apply_eq,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul,
    readout_matrix]
  rfl

variable {A S}

theorem Ready.normalized (a : Ready w A r) (nn : 0 ≤ r) (S : ∀ i, SectionSpace (H i))
    {J : V → Type*} (b : ∀ i, HilbertBasis (J i) ℂ (H i))
    (s : List V) (hs : FullOrder s) :
    bare A S ≠ 0 ∧ (∀ z, marked S A u f z = bare A S * (1 + z * twoPoint S A u f)) ∧
    twoPoint S A u f = readout f (fun i => (S i).P (green (cut S A) u i)) := by
  have sm := ((cut_rows a.rows S).joint_le nn).trans_lt a.small
  have st : Stable (⊤ : Filter Unit) () w (fun _ => cut S A) s.toFinset r := by
    rw [hs.2]
    refine ⟨a.small,fun _ => cut_rows a.rows S,fun _ _ => .const _,fun i j => ?_⟩
    have d (i) : Dyadic (⊤ : Filter Unit) () 0 (fun _ => (S i).P) :=
      .bounded zero_le_one (fun _ => (S i).norm)
    have h := (a.weight i j).comp (d j) (.const _) (.const _) (w.nn i j) le_rfl (add_zero _).symm.le
    exact (d i).comp h (.const _) (.const _) le_rfl (w.nn i j) (zero_add _).symm.le
  have nz : bare A S ≠ 0 := by
    have rows : Rows (cut S A) s.toFinset r := st.rows ()
    have det := (cut_supported S A).determinant b s hs.1 a.small rows
    rw [bare,←hs.2,det]
    exact ((st.eliminate b s hs.1).1 ()).2
  have eq : twoPoint S A u f = readout f (fun i => (S i).P (green (cut S A) u i)) := by
    rw [twoPoint,marked_affine S A u f sm,one_mul,div_eq_iff nz]
    ring
  exact ⟨nz,fun z => by rw [eq]; exact marked_affine S A u f sm z,eq⟩

theorem Ready.source_limit (a : Ready w A r) (nn : 0 ≤ r)
    {J : V → Type*} (b : ∀ i, HilbertBasis (J i) ℂ (H i))
    (s : List V) (hs : FullOrder s) {S : X → ∀ i,SectionSpace (H i)} (h : Exhausts l S) :
    Tendsto (fun x => twoPoint (S x) A u f) l (𝓝 (readout f (green A u))) := by
  have hy := a.green_limit nn h (tendsto_const_nhds (x:=u))
  apply Tendsto.congr (f₁:=fun x => readout f (fun i => (S x i).P (green (cut (S x) A) u i)))
  · exact fun x => (a.normalized u f nn (S x) b s hs).2.2.symm
  apply tendsto_finset_sum
  intro i _
  apply (f i).continuous.continuousAt.tendsto.comp
  have t := tendsto_pi_nhds.mp hy i
  have d : Tendsto (fun x => (S x i).P (green (cut (S x) A) u i - green A u i)) l (𝓝 0) := by
    apply squeeze_zero_norm (fun x => (S x i).space.norm_starProjection_apply_le _)
    simpa using (t.sub_const (green A u i)).norm
  simpa only [map_sub,sub_add_cancel,zero_add] using d.add (h i (green A u i))

end UV.VisitCycle
