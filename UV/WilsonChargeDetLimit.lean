import UV.WilsonChargeDetBound
import Mathlib.LinearAlgebra.Matrix.Block

/-! Unrestricted finite-section convergence of the trace-subtracted
determinant for any square-summable Fourier matrix. -/
noncomputable section
namespace UV.WilsonCharge
open Matrix Finset Filter Set
open scoped Matrix.Norms.Frobenius Topology
variable {I : Type*} [DecidableEq I]

def fourierSection (A : I→I→ℂ) (s : Finset I) : Matrix s s ℂ := fun i j => A i j
private def padded (A : I→I→ℂ) (s t : Finset I) : Matrix t t ℂ := fun i j =>
  if (i:I)∈s then if (j:I)∈s then A i j else 0 else 0

def sectionDet (A : I→I→ℂ) (s : Finset I) := regularizedDet (fourierSection A s)

private theorem cut_sum {E : Type*} [AddCommMonoid E] {s t : Finset I} (sub : s⊆t) (f : I→E) :
    (∑ i : t, if (i:I)∈s then f i else 0) = ∑ i : s,f i := by
  rw [sum_coe_sort t (fun i : I => if i∈s then f i else 0),sum_coe_sort s f,←sum_filter]
  congr 1
  ext i; simp only [mem_filter]; exact ⟨And.right,fun hi => ⟨sub hi,hi⟩⟩

private theorem pad_trace (A : I→I→ℂ) {s t : Finset I} (sub : s⊆t) :
    (padded A s t).trace=(fourierSection A s).trace := by
  simp only [trace,Matrix.diag,fourierSection]
  rw [←cut_sum sub (fun i => A i i)]
  apply sum_congr rfl; intro i _
  by_cases hi : (i:I)∈s <;> simp [padded,hi]

private theorem pad_det (A : I→I→ℂ) {s t : Finset I} (sub : s⊆t) :
    regularizedDet (padded A s t) = sectionDet A s := by
  let p := fun i : t => (i:I)∈s
  let E : {i:t // p i} ≃ s :=
    {toFun := fun i => ⟨i.1.1,i.2⟩,invFun := fun i => ⟨⟨i.1,sub i.2⟩,i.2⟩,
     left_inv := fun _ => rfl,right_inv := fun _ => rfl}
  let D := 1+padded A s t
  have cross (i : t) (hi : ¬p i) (j : t) (hj : p j) : D i j=0 := by
    have ne : i≠j := fun eq => hi (eq ▸ hj)
    simp [D,padded,ne,show (i:I)∉s from hi]
  have upper : D.toSquareBlockProp p = (1+fourierSection A s).submatrix E E := by
    ext i j
    change D i j = (1+fourierSection A s) (E i) (E j)
    simp only [D,Matrix.add_apply,Matrix.one_apply,padded,if_pos (show (i.val:I)∈s from i.2),if_pos (show (j.val:I)∈s from j.2),
      Equiv.apply_eq_iff_eq,fourierSection,Subtype.val_inj]
    rfl
  have lower : D.toSquareBlockProp (fun i => ¬p i) = 1 := by
    ext i j
    change D i j = _
    simp only [D,Matrix.add_apply,Matrix.one_apply,padded,if_neg (show (i.val:I)∉s from i.2),add_zero,Subtype.val_inj]
  have det : D.det = (1+fourierSection A s).det := by
    rw [twoBlockTriangular_det D p cross,upper,det_submatrix_equiv_self,lower,det_one,mul_one]
  exact congrArg₂ (·*·) det (congrArg (fun x : ℂ => Complex.exp (-x)) (pad_trace A sub))

private theorem pad_square (A : I→I→ℂ) {s t : Finset I} (sub : s⊆t) :
    squareSum (padded A s t) = squareSum (fourierSection A s) := by
  rw [squareSum,squareSum]
  let f (i : I) := ∑ j:s,‖A i j‖^2
  have row (i : t) : (∑ j:t,‖padded A s t i j‖^2) = if (i:I)∈s then f i else 0 := by
    by_cases hi : (i:I)∈s
    · rw [if_pos hi]
      simpa [padded,hi,apply_ite,dite_eq_ite] using cut_sum sub (fun j => ‖A i j‖^2)
    · simp [padded,hi]
  simp_rw [row]
  exact cut_sum sub f

private theorem pad_distance (A : I→I→ℂ) {s t : Finset I} (sub : s⊆t) :
    ‖fourierSection A t-padded A s t‖^2 =
      squareSum (fourierSection A t)-squareSum (fourierSection A s) := by
  rw [frobenius_square,←pad_square A sub]
  unfold squareSum
  simp only [←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases hi : (i:I)∈s <;> by_cases hj : (j:I)∈s <;> simp [fourierSection,padded,hi,hj]

omit [DecidableEq I] in
theorem fourier_section_square_sum (A : I→I→ℂ) (s : Finset I) :
    squareSum (fourierSection A s) = ∑ q ∈ s ×ˢ s, ‖A q.1 q.2‖^2 := by
  rw [sum_product]
  change (∑ i:s,∑ j:s,‖A i j‖^2) = _
  rw [sum_coe_sort s (fun i : I => ∑ j:s,‖A i j‖^2)]
  apply sum_congr rfl
  intro i _
  exact sum_coe_sort s (fun j : I => ‖A i j‖^2)

/-- The regularized determinant of an arbitrary square-summable infinite
Fourier matrix exists along all finite sections, including non-nested
exhaustions. No contractive-neighborhood hypothesis is required. -/
theorem unrestricted_det_limit (A : I→I→ℂ) (hs : Summable (fun q : I×I => ‖A q.1 q.2‖^2)) :
    ∃ z : ℂ, Tendsto (sectionDet A) atTop (𝓝 z) ∧
      ‖z‖ ≤ Real.exp ((∑' q : I×I, ‖A q.1 q.2‖^2)/2) := by
  let M := ∑' q : I×I, ‖A q.1 q.2‖^2
  let H := fun s : Finset I => squareSum (fourierSection A s)
  have m0 : 0≤M := tsum_nonneg fun _ => sq_nonneg _
  have bnd (s : Finset I) : H s ≤ M := by
    rw [show H s=_ from fourier_section_square_sum A s]
    exact hs.sum_le_tsum _ fun _ _ => sq_nonneg _
  have lim : Tendsto H atTop (𝓝 M) := by
    have t := hs.hasSum.comp (tendsto_finset_prod_atTop.comp (tendsto_atTop_diagonal (α:=Finset I)))
    exact t.congr (fun s => (fourier_section_square_sum A s).symm)
  let B := Real.sqrt M
  let C := Real.exp ((2*B+1)^2/2)
  have c0 : 0<C := Real.exp_pos _
  have near {s t : Finset I} (sub : s⊆t) :
      ‖sectionDet A t-sectionDet A s‖ ≤ C*‖fourierSection A t-padded A s t‖ := by
    let F := fourierSection A t
    let P := padded A s t
    have small (u : ℝ) (h : u^2≤M) : u≤B := Real.le_sqrt_of_sq_le h
    have bp : ‖P‖≤B := small _ (by rw [frobenius_square,pad_square A sub]; exact bnd s)
    have bd : ‖F-P‖≤B := small _ (by rw [pad_distance A sub]; exact (sub_le_self _ (sum_nonneg fun i _ =>
      sum_nonneg fun j _ => sq_nonneg _)).trans (bnd t))
    rw [←pad_det A sub]
    apply (regularized_det_difference F P).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith only [bp,bd]) 2) (by norm_num)
  have cc : Cauchy (map (sectionDet A) atTop) := by
    apply Metric.cauchy_iff.mpr
    refine ⟨inferInstance,fun ε he => ?_⟩
    let δ := ε/(3*C)
    have d0 : 0<δ := div_pos he (by positivity)
    obtain ⟨s0,hs0⟩ := eventually_atTop.mp (lim.eventually_const_lt (show M-δ^2<M by linarith [sq_pos_of_pos d0]))
    have good (t : Finset I) (ht : s0⊆t) : ‖sectionDet A t-sectionDet A s0‖ < ε/3 := by
      have low := hs0 s0 le_rfl
      have hi := bnd t
      have small : ‖fourierSection A t-padded A s0 t‖ < δ := by
        apply (sq_lt_sq₀ (norm_nonneg _) d0.le).mp
        rw [pad_distance A ht]
        change H t - H s0 < δ^2
        linarith
      have step := (near ht).trans_lt (mul_lt_mul_of_pos_left small c0)
      exact step.trans_eq (by dsimp only [δ]; field_simp)
    refine ⟨sectionDet A '' Set.Ici s0,image_mem_map (Ici_mem_atTop _),?_⟩
    rintro x ⟨s,hs,rfl⟩ y ⟨t,ht,rfl⟩
    have d := dist_triangle (sectionDet A s) (sectionDet A s0) (sectionDet A t)
    rw [dist_comm (sectionDet A s0) _,dist_eq_norm,dist_eq_norm,dist_eq_norm] at d
    rw [dist_eq_norm]
    linarith only [d,good s hs,good t ht,he]
  obtain ⟨z,hz⟩ := cauchy_iff_exists_le_nhds.mp cc
  have tz : Tendsto (sectionDet A) atTop (𝓝 z) := hz
  refine ⟨z,tz,le_of_tendsto tz.norm (.of_forall fun s => ?_)⟩
  exact (regularized_det_bound _).trans (Real.exp_le_exp.mpr (by exact div_le_div_of_nonneg_right (bnd s) (by norm_num)))

end UV.WilsonCharge
