import Mathlib.Analysis.Complex.LocallyUniformLimit
import UV.ContinueTwoBandFredholm
import UV.WilsonSoftDeterminant
import UV.ContinueTwoBandFredholmLimit

/-! Subtracting the entire linear trace before removing finite sections
of a Hilbert–Schmidt operator. The Fredholm construction holds for every
operator norm. The logarithmic expansion uses a strict norm ball. -/

noncomputable section
open Filter Matrix Finset UV.SectorPlane
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace
namespace UV.WilsonSoft
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (b : HilbertBasis I ℂ H) [DecidableEq I]

private def projected (s : Finset I) (A : H →L[ℂ] H) (x : H) : ℕ → H
  | 0 => schurProject b s x
  | n+1 => schurProject b s (A (projected s A x n))

omit [CompleteSpace H] [DecidableEq I] in
private theorem projected_bound (s : Finset I) (A : H →L[ℂ] H) (x : H) (n : ℕ) :
    ‖projected b s A x n‖ ≤ ‖A‖^n*‖x‖ := by
  induction n with
  | zero => simpa [projected] using schur_project_le b s x
  | succ n ih =>
    apply (schur_project_le b s _).trans
    apply (A.le_opNorm _).trans
    simpa [pow_succ',mul_assoc] using mul_le_mul_of_nonneg_left ih (norm_nonneg A)

omit [CompleteSpace H] [DecidableEq I] in
private theorem projected_limit (A : H →L[ℂ] H) (x : H) (n : ℕ) :
    Tendsto (fun s => projected b s A x n) atTop (𝓝 ((A^n) x)) := by
  induction n with
  | zero => simpa [projected] using schur_project_tendsto b x
  | succ n ih =>
    rw [pow_succ']
    exact schur_project_tendsto_varying b _ (A.continuous.continuousAt.tendsto.comp ih)

omit [CompleteSpace H] in
private theorem run (s : Finset I) (A : H →L[ℂ] H) (i : s) (n : ℕ) :
    let a := schurSection b s A
    let e := EuclideanSpace.single i (1:ℂ)
    schurWrite b s (Matrix.toEuclideanCLM (n:=s) (𝕜:=ℂ) (a^(n+1)) e) =
      projected b s A (A (b i)) n := by
  intro a e
  induction n with
  | zero =>
    rw [pow_one,schur_section_action]
    have h : schurWrite b s e=b i := by classical simp [e,schurWrite,EuclideanSpace.single_apply]
    rw [h]
    rfl
  | succ n ih =>
    rw [pow_succ' a (n+1),map_mul,ContinuousLinearMap.mul_apply,schur_section_action,ih]
    rfl

private def diagonal (s : Finset I) (A : H →L[ℂ] H) (n : ℕ) (i : I) :=
  if i∈s then inner ℂ (A.adjoint (b i)) (projected b s A (A (b i)) n) else 0

private theorem diagonal_trace (s : Finset I) (A : H →L[ℂ] H) (n : ℕ) :
    ∑' i, diagonal b s A n i = ((schurSection b s A)^(n+2)).trace := by
  classical
  rw [tsum_eq_sum (s:=s) (fun i hi => show diagonal b s A n i=0 from if_neg hi),
    Matrix.trace,←Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro i _
  let a := schurSection b s A
  let e := EuclideanSpace.single i (1:ℂ)
  let N := a^(n+2)
  have hdiag : N i i = (Matrix.toEuclideanCLM (n:=s) (𝕜:=ℂ) N e) i := by
    change _ = (N *ᵥ Pi.single i 1) i
    rw [Matrix.mulVec_single_one]
    rfl
  change diagonal b s A n i=N i i
  rw [diagonal,if_pos i.property,ContinuousLinearMap.adjoint_inner_left,hdiag]
  dsimp only [N]
  rw [pow_succ' a (n+1),map_mul,ContinuousLinearMap.mul_apply,schur_section_action,run]
  rfl

/-- Infinite trace of A^(n+2), with the two Hilbert–Schmidt ends exposed. -/
def hsPowerTrace (A : H →L[ℂ] H) (n : ℕ) :=
  ∑' i, inner ℂ (A.adjoint (b i)) ((A^n) (A (b i)))

theorem hs_power_trace_limit (A : H →L[ℂ] H)
    (hadj : Summable (fun i => ‖A.adjoint (b i)‖^2))
    (hA : Summable (fun i => ‖A (b i)‖^2)) (n : ℕ) :
    let c := fun i => ‖A.adjoint (b i)‖*‖A (b i)‖
    Tendsto (fun s : Finset I => ((schurSection b s A)^(n+2)).trace) atTop (𝓝 (hsPowerTrace b A n)) ∧
      ∀ s : Finset I, ‖((schurSection b s A)^(n+2)).trace‖ ≤ ‖A‖^n*(∑' i, c i) := by
  intro c
  have cs : Summable c := by
    apply ((hadj.add hA).mul_left (1/2)).of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    intro i
    change ‖A.adjoint (b i)‖*‖A (b i)‖ ≤ 1/2*(‖A.adjoint (b i)‖^2+‖A (b i)‖^2)
    nlinarith only [sq_nonneg (‖A.adjoint (b i)‖-‖A (b i)‖)]
  have dom (s : Finset I) (i : I) : ‖diagonal b s A n i‖ ≤ ‖A‖^n*c i := by
    unfold diagonal
    split_ifs
    · apply (norm_inner_le_norm _ _).trans
      exact (mul_le_mul_of_nonneg_left (projected_bound b s A _ n) (norm_nonneg _)).trans_eq (by dsimp [c]; ring)
    · simp only [norm_zero]; dsimp only [c]; positivity
  have hs := cs.mul_left (‖A‖^n)
  have term (i : I) : Tendsto (fun s => diagonal b s A n i) atTop
      (𝓝 (inner ℂ (A.adjoint (b i)) ((A^n) (A (b i))))) := by
    apply (tendsto_const_nhds.inner (𝕜:=ℂ) (projected_limit b A _ n)).congr'
    filter_upwards [eventually_ge_atTop ({i} : Finset I)] with s hs
    exact (if_pos (hs (Finset.mem_singleton_self i))).symm
  constructor
  · simpa only [diagonal_trace] using tendsto_tsum_of_dominated_convergence hs term (Eventually.of_forall dom)
  · intro s
    have hn := hs.of_nonneg_of_le (fun i => norm_nonneg _) (dom s)
    rw [←diagonal_trace,←tsum_mul_left]
    exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum (dom s) hs)

/-- For arbitrary nonnormal A of norm strictly less than one, the literal
corrected finite determinants det(1−A_s) exp(tr A_s) converge to a nonzero
exponential. Its absolutely convergent logarithm starts with −tr(A²)/2. -/
theorem hilbert_schmidt_regularized_sections (A : H →L[ℂ] H) (small : ‖A‖<1)
    (hA : Summable (fun i => ‖A (b i)‖^2)) :
    let t := fun n : ℕ => hsPowerTrace b A n / ((n:ℂ)+2)
    Summable (fun n => ‖t n‖) ∧
      Tendsto (fun s : Finset I => (1-schurSection b s A).det * Complex.exp (schurSection b s A).trace) atTop
        (𝓝 (Complex.exp (-(∑' n, t n)))) := by
  intro t
  have adj := UV.SectorPlane.SlabKernel.square_adjoint_columns b A hA
  let c := ∑' i, ‖A.adjoint (b i)‖*‖A (b i)‖
  let N := fun s => schurSection b s A
  let f := fun (s : Finset I) (n : ℕ) => ((N s)^(n+2)).trace/((n:ℂ)+2)
  have hb := hs_power_trace_limit b A adj hA
  have hs := (summable_geometric_of_lt_one (norm_nonneg A) small).mul_right c
  have est (s : Finset I) (n : ℕ) : ‖f s n‖≤‖A‖^n*c := by
    have q : 1 ≤ ‖(n:ℂ)+2‖ := by
      rw [←Nat.cast_ofNat (R:=ℂ) (n:=2),←Nat.cast_add,Complex.norm_natCast]
      exact_mod_cast Nat.le_add_left 1 (n+1)
    rw [show ‖f s n‖=‖((N s)^(n+2)).trace‖/‖(n:ℂ)+2‖ by dsimp only [f]; rw [norm_div]]
    exact (div_le_self (norm_nonneg _) q).trans ((hb n).2 s)
  have lim (n : ℕ) : Tendsto (fun s => f s n) atTop (𝓝 (t n)) := ((hb n).1).div_const _
  refine ⟨hs.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => le_of_tendsto (lim n).norm (Eventually.of_forall fun s => est s n)),?_⟩
  have conv := tendsto_tsum_of_dominated_convergence hs lim (Eventually.of_forall est)
  apply (Complex.continuous_exp.continuousAt.tendsto.comp conv.neg).congr'
  filter_upwards with s
  have ns : ‖N s‖<1 := (schur_section_opnorm b s A).trans_lt small
  have fs : Summable (f s) := (hs.of_nonneg_of_le (fun _ => norm_nonneg _) (est s)).of_norm
  let all := fun n : ℕ => ((N s)^(n+1)).trace/((n:ℂ)+1)
  have tail (n : ℕ) : all (n+1) = f s n := by dsimp only [all,f]; rw [Nat.cast_add,Nat.cast_one,show (n:ℂ)+1+1=(n:ℂ)+2 by ring]
  have e : ∑' n, all n = (N s).trace+∑' n, f s n := by
    have st := (summable_nat_add_iff 1).mp (show Summable (fun n => all (n+1)) by simpa only [tail] using fs)
    rw [st.tsum_eq_zero_add]
    simp only [tail,all,zero_add,Nat.cast_zero,pow_one,div_one]
  rw [twoBand_contractive_det_series _ ns,←Complex.exp_add]
  change Complex.exp (-(∑' n, f s n)) = Complex.exp (-(∑' n, all n)+(N s).trace)
  rw [e]; congr 1; ring

private def correctingWeight (n : ℕ) : ℝ :=
  ((n+1).factorial:ℝ)⁻¹-((n+2).factorial:ℝ)⁻¹

private theorem weight_bounds (n : ℕ) : 0≤correctingWeight n ∧ correctingWeight n≤1 := by
  have hp : 0<((n+1).factorial:ℝ) := by positivity
  have hn : (1:ℝ)≤(n+1).factorial := by exact_mod_cast Nat.factorial_pos (n+1)
  have hm : ((n+1).factorial:ℝ)≤(n+2).factorial := by exact_mod_cast Nat.factorial_le (show n+1≤n+2 by omega)
  exact ⟨sub_nonneg.mpr (inv_anti₀ hp hm), (sub_le_self _ (by positivity)).trans (inv_le_one_of_one_le₀ hn)⟩

/-- Coefficients of the entire trace-class correction, including the square
that removes the linear trace. -/
private theorem correction_series {X : Type*} [NormedRing X] [NormedAlgebra ℂ X] [CompleteSpace X]
    (A : X) :
    HasSum (fun n => (correctingWeight n:ℂ) • A^(n+2)) (1-(1-A)*NormedSpace.exp ℂ A) := by
  let p := fun n : ℕ => ((n.factorial:ℂ)⁻¹) • A^n
  have he : HasSum p (NormedSpace.exp ℂ A) := NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ) A
  have tail (m : ℕ) : HasSum (fun n => p (n+m)) (NormedSpace.exp ℂ A-∑ n∈Finset.range m,p n) := by
    exact (hasSum_nat_add_iff' m).mpr he
  have left := (tail 1).mul_left A
  have right := tail 2
  convert left.sub right using 1
  · funext n
    dsimp only [p,correctingWeight]
    rw [Complex.ofReal_sub,Complex.ofReal_inv,Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_natCast,
      sub_smul,mul_smul_comm,←pow_succ' A (n+1)]
  · simp [p,Finset.sum_range_succ,mul_sub,sub_mul]
    abel

/-- The ordinary determinant in each finite section is taken on the
literal operator (1−A_s) exp(A_s). -/
theorem corrected_operator_sections (A : H →L[ℂ] H) (small : ‖A‖<1)
    (hA : Summable (fun i => ‖A (b i)‖^2)) :
    Tendsto (fun s : Finset I => ((1-schurSection b s A) * NormedSpace.exp ℂ (schurSection b s A)).det)
      atTop (𝓝 (Complex.exp (-(∑' n : ℕ, hsPowerTrace b A n / ((n:ℂ)+2))))) := by
  simpa only [Matrix.det_mul,determinant_exponential] using (hilbert_schmidt_regularized_sections b A small hA).2

/-- Columns of the power-series factor left after removing one bounded operator
from the second and higher powers of the exponential correction. -/
def correctionColumn (A : H →L[ℂ] H) (i : I) :=
  ∑' n : ℕ, (correctingWeight n:ℂ) • ((A^n) (A (b i)))

private def cutColumn (s : Finset I) (A : H →L[ℂ] H) (i : I) :=
  ∑' n : ℕ, (correctingWeight n:ℂ) • projected b s A (A (b i)) n

private theorem factorial_weight (n : ℕ) : correctingWeight n ≤ ((n.factorial : ℝ))⁻¹ := by
  apply (sub_le_self _ (by positivity)).trans
  exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.le_succ n))

private def expBudget (r : ℝ) := ∑' n : ℕ, r^n / (n.factorial:ℝ)

omit [CompleteSpace H] in
private theorem weighted_bound {x y : H} {r : ℝ} (n : ℕ) (h : ‖y‖≤r^n*‖x‖) :
    ‖(correctingWeight n:ℂ) • y‖ ≤ (r^n/(n.factorial:ℝ))*‖x‖ := by
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (weight_bounds n).1,div_eq_mul_inv]
  exact (mul_le_mul (factorial_weight n) h (norm_nonneg _) (by positivity)).trans_eq (by ring)

omit [DecidableEq I] in
private theorem column_limit (A : H →L[ℂ] H) (i : I) :
    Tendsto (fun s => cutColumn b s A i) atTop (𝓝 (correctionColumn b A i)) ∧
      ∀ s, ‖cutColumn b s A i‖ ≤ expBudget ‖A‖*‖A (b i)‖ := by
  let g := fun n : ℕ => (‖A‖^n/(n.factorial:ℝ))*‖A (b i)‖
  have summ : Summable g := (Real.summable_pow_div_factorial ‖A‖).mul_right _
  have bd (s : Finset I) (n : ℕ) :
      ‖(correctingWeight n:ℂ) • projected b s A (A (b i)) n‖ ≤ g n :=
    weighted_bound n (projected_bound b s A _ n)
  refine ⟨tendsto_tsum_of_dominated_convergence summ (fun n => (projected_limit b A _ n).const_smul _) (Eventually.of_forall bd),?_⟩
  intro s
  have h := summ.of_nonneg_of_le (fun _ => norm_nonneg _) (bd s)
  exact ((norm_tsum_le_tsum_norm h).trans (h.tsum_le_tsum (bd s) summ)).trans_eq (tsum_mul_right ..)

private theorem off_diagonal (s : Finset I) (A : H →L[ℂ] H) (i j : s) (n : ℕ) :
    ((schurSection b s A)^(n+2)) i j =
      inner ℂ (A.adjoint (b i)) (projected b s A (A (b j)) n) := by
  let a := schurSection b s A
  let e := EuclideanSpace.single j (1:ℂ)
  have hdiag : (a^(n+2)) i j = (Matrix.toEuclideanCLM (n:=s) (𝕜:=ℂ) (a^(n+2)) e) i := by
    change _ = ((a^(n+2)) *ᵥ Pi.single j 1) i
    rw [Matrix.mulVec_single_one]
    rfl
  change (a^(n+2)) i j=_
  rw [hdiag,ContinuousLinearMap.adjoint_inner_left,pow_succ' a (n+1),map_mul,
    ContinuousLinearMap.mul_apply,schur_section_action,run]
  rfl

private theorem corrected_entry (s : Finset I) (A : H →L[ℂ] H)
    (i j : s) :
    let a := schurSection b s A
    ((1-a)*NormedSpace.exp ℂ a) i j =
      (1 : Matrix s s ℂ) i j - inner ℂ (A.adjoint (b i)) (cutColumn b s A j) := by
  intro a
  let u := fun n : ℕ => (correctingWeight n:ℂ) • projected b s A (A (b j)) n
  have hu : Summable u :=
    ((Real.summable_pow_div_factorial ‖A‖).mul_right ‖A (b j)‖).of_norm_bounded
      (fun n => weighted_bound n (projected_bound b s A _ n))
  have h := (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap.hasSum (correction_series a)
  have v := (innerSL ℂ (A.adjoint (b i))).hasSum hu.hasSum
  have eq : (1-(1-a)*NormedSpace.exp ℂ a) i j = inner ℂ (A.adjoint (b i)) (cutColumn b s A j) := by
    apply h.unique
    convert v using 1
    funext n
    change (correctingWeight n:ℂ)*((schurSection b s A)^(n+2)) i j =
      inner ℂ (A.adjoint (b i)) ((correctingWeight n:ℂ) • projected b s A (A (b j)) n)
    rw [inner_smul_right,off_diagonal]
  rw [Matrix.sub_apply] at eq
  linear_combination -eq

private def cutMinor (s t : Finset I) (A : H →L[ℂ] H) :=
  if t ⊆ s then (Matrix.of (fun i j : t => -inner ℂ (A.adjoint (b i)) (cutColumn b s A j))).det else 0

omit [DecidableEq I] in
/-- Absolute nuclear budget for the two factors of the exponential correction. -/
theorem corrected_nuclear_budget (A : H →L[ℂ] H) (hA : Summable (fun i => ‖A (b i)‖^2)) :
    Summable (fun i => ‖A.adjoint (b i)‖*‖correctionColumn b A i‖) := by
  let K := expBudget ‖A‖
  have K0 : 0≤K := tsum_nonneg fun n => div_nonneg (pow_nonneg (norm_nonneg _) n) (by positivity)
  apply (((SlabKernel.square_adjoint_columns b A hA).add hA).mul_left (K/2)).of_nonneg_of_le
    (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro i
  have hb := le_of_tendsto' (column_limit b A i).1.norm (column_limit b A i).2
  apply (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans
  change ‖A.adjoint (b i)‖*(K*‖A (b i)‖)≤ K/2*(‖A.adjoint (b i)‖^2+‖A (b i)‖^2)
  nlinarith only [mul_nonneg K0 (sq_nonneg (‖A.adjoint (b i)‖-‖A (b i)‖))]

/-- The ordinary Fredholm expansion of the corrected infinite operator and
the finite regularized determinants have the same limit. The nuclear columns
use the actual power-series remainder of the exponential. -/
theorem unrestricted_corrected_fredholm (A : H →L[ℂ] H)
    (hA : Summable (fun i => ‖A (b i)‖^2)) :
    Tendsto (fun s : Finset I => ((1-schurSection b s A)*NormedSpace.exp ℂ (schurSection b s A)).det)
      atTop (𝓝 (schurNuclearDet (fun i => A.adjoint (b i)) (correctionColumn b A))) := by
  classical
  let K := expBudget ‖A‖
  have K0 : 0≤K := tsum_nonneg fun n => div_nonneg (pow_nonneg (norm_nonneg _) n) (by positivity)
  let c := fun i => ‖A.adjoint (b i)‖ * (K*‖A (b i)‖)
  have c0 (i) : 0≤c i := by dsimp only [c]; positivity
  have hAdj := SlabKernel.square_adjoint_columns b A hA
  have cs : Summable c := by
    apply ((hAdj.add hA).mul_left (K/2)).of_nonneg_of_le c0
    intro i
    change ‖A.adjoint (b i)‖*(K*‖A (b i)‖)≤ K/2*(‖A.adjoint (b i)‖^2+‖A (b i)‖^2)
    nlinarith only [mul_nonneg K0 (sq_nonneg (‖A.adjoint (b i)‖-‖A (b i)‖))]
  have bd (s t : Finset I) : ‖cutMinor b s t A‖≤∏ i∈t,c i := by
    unfold cutMinor
    split_ifs
    · have ub := schur_mixed_gram_bound (fun i : t => A.adjoint (b i)) (fun j : t => -cutColumn b s A j)
      simp only [inner_neg_right,norm_neg] at ub
      apply ub.trans
      rw [←Finset.prod_coe_sort t c]
      exact Finset.prod_le_prod (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (fun i _ => mul_le_mul_of_nonneg_left ((column_limit b A i).2 s) (norm_nonneg _))
    · rw [norm_zero]
      exact Finset.prod_nonneg fun i _ => c0 i
  have term (t : Finset I) : Tendsto (fun s => cutMinor b s t A) atTop
      (𝓝 ((Matrix.of fun i j : t => -inner ℂ (A.adjoint (b i)) (correctionColumn b A j)).det)) := by
    have point : Tendsto (fun s => Matrix.of (fun i j : t => -inner ℂ (A.adjoint (b i)) (cutColumn b s A j))) atTop
        (𝓝 (Matrix.of (fun i j : t => -inner ℂ (A.adjoint (b i)) (correctionColumn b A j)))) :=
      tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
        (tendsto_const_nhds.inner (𝕜:=ℂ) (column_limit b A j).1).neg
    apply (continuous_id.matrix_det.continuousAt.tendsto.comp point).congr'
    filter_upwards [eventually_ge_atTop t] with s hs
    exact (if_pos hs).symm
  apply (tendsto_tsum_of_dominated_convergence (schur_finset_product_summable c c0 cs) term (Eventually.of_forall bd)).congr
  intro s
  change (∑' t,cutMinor b s t A) = _
  rw [tsum_eq_sum (s:=s.powerset) (fun t ht => show cutMinor b s t A=0 from if_neg (fun hs => ht (Finset.mem_powerset.mpr hs)))]
  let a := schurSection b s A
  have eq : (1-a)*NormedSpace.exp ℂ a =
      1+Matrix.of (fun i j : s => -inner ℂ (A.adjoint (b i)) (cutColumn b s A j)) := by
    ext i j
    simpa only [Matrix.add_apply,Matrix.of_apply,sub_eq_add_neg] using corrected_entry b s A i j
  rw [eq,schur_cut_minor_sum s (fun i j : I => -inner ℂ (A.adjoint (b i)) (cutColumn b s A j))]
  exact Finset.sum_congr rfl (fun t ht => if_pos (Finset.mem_powerset.mp ht))

/-- Contractive specialization used by the logarithmic trace expansion. -/
theorem corrected_fredholm_limit (A : H →L[ℂ] H) (small : ‖A‖<1)
    (hA : Summable (fun i => ‖A (b i)‖^2)) :
    Tendsto (fun s : Finset I => ((1-schurSection b s A)*NormedSpace.exp ℂ (schurSection b s A)).det)
      atTop (𝓝 (schurNuclearDet (fun i => A.adjoint (b i)) (correctionColumn b A))) := by
  have _ := small
  exact unrestricted_corrected_fredholm b A hA

theorem corrected_fredholm_log (A : H →L[ℂ] H) (small : ‖A‖<1)
    (hA : Summable (fun i => ‖A (b i)‖^2)) :
    schurNuclearDet (fun i => A.adjoint (b i)) (correctionColumn b A) =
      Complex.exp (-(∑' n : ℕ, hsPowerTrace b A n / ((n:ℂ)+2))) :=
  tendsto_nhds_unique (corrected_fredholm_limit b A small hA) (corrected_operator_sections b A small hA)


omit [DecidableEq I] in
/-- These nuclear columns represent the correction of the infinite operator
itself. In particular its full matrix, before taking any determinant, is the
identity minus the product with the Hilbert–Schmidt left factor. -/
theorem unrestricted_corrected_entry (A : H →L[ℂ] H) (i j : I) :
    inner ℂ (b i) (((1-A)*NormedSpace.exp ℂ A) (b j)) =
      inner ℂ (b i) (b j) - inner ℂ (A.adjoint (b i)) (correctionColumn b A j) := by
  let u := fun n : ℕ => (correctingWeight n:ℂ) • ((A^n) (A (b j)))
  have ub (n : ℕ) : ‖(A^n) (A (b j))‖ ≤ ‖A‖^n*‖A (b j)‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',ContinuousLinearMap.mul_apply]
      exact (A.le_opNorm _).trans ((mul_le_mul_of_nonneg_left ih (norm_nonneg _)).trans_eq (by rw [pow_succ']; ring))
  have hu : Summable u :=
    ((Real.summable_pow_div_factorial ‖A‖).mul_right ‖A (b j)‖).of_norm_bounded
      (fun n => weighted_bound n (ub n))
  have sum := ((ContinuousLinearMap.apply ℂ H (b j)).hasSum (correction_series A))
  have eq : (1-(1-A)*NormedSpace.exp ℂ A) (b j) = A (correctionColumn b A j) := by
    apply sum.unique
    convert A.hasSum hu.hasSum using 1
    funext n
    change (correctingWeight n:ℂ) • (A^(n+2)) (b j) = A (u n)
    rw [show A^(n+2)=A*(A^n*A) by rw [←pow_succ,pow_succ' A (n+1)]]
    simp only [ContinuousLinearMap.mul_apply,u,map_smul]
  change b j-((1-A)*NormedSpace.exp ℂ A) (b j)=_ at eq
  have act := congrArg (inner ℂ (b i)) eq
  rw [inner_sub_right] at act
  rw [ContinuousLinearMap.adjoint_inner_left]
  linear_combination -act


omit [DecidableEq I] in
theorem full_corrected_operator_entry (A : H →L[ℂ] H) (small : ‖A‖<1) (i j : I) :
    inner ℂ (b i) (((1-A)*NormedSpace.exp ℂ A) (b j)) =
      inner ℂ (b i) (b j) - inner ℂ (A.adjoint (b i)) (correctionColumn b A j) := by
  have _ := small
  exact unrestricted_corrected_entry b A i j

omit [CompleteSpace H] [DecidableEq I] in
private theorem projected_filter {J : Type*} {l : Filter J} {s : J → Finset I}
    (hs : Tendsto s l atTop) {x : J → H} {y : H} (hx : Tendsto x l (𝓝 y)) :
    Tendsto (fun j => schurProject b (s j) (x j)) l (𝓝 y) := by
  have sub (j) : schurProject b (s j) (x j) - schurProject b (s j) y =
      schurProject b (s j) (x j-y) := by
    simp [schurProject,schurWrite,schurRead,inner_sub_right,sub_smul,Finset.sum_sub_distrib]
  have t : Tendsto (fun j => schurProject b (s j) (x j)-schurProject b (s j) y) l (𝓝 0) := by
    apply squeeze_zero_norm' (Eventually.of_forall fun j => (sub j) ▸ schur_project_le b _ _)
    simpa only [sub_self,norm_zero] using (hx.sub (tendsto_const_nhds (x:=y))).norm
  simpa using t.add ((schur_project_tendsto b y).comp hs)

omit [CompleteSpace H] in
private theorem eval_tendsto {J : Type*} {l : Filter J} {F : J → H →L[ℂ] H} {x : J → H}
    {A : H →L[ℂ] H} {v : H} (hF : Tendsto F l (𝓝 A)) (hx : Tendsto x l (𝓝 v)) :
    Tendsto (fun j => F j (x j)) l (𝓝 (A v)) :=
  ((continuous_fst.clm_apply continuous_snd : Continuous (fun p : (H →L[ℂ] H) × H => p.1 p.2)).tendsto _).comp (hF.prodMk_nhds hx)

private theorem regularized_trace_factor {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℂ) (small : ‖A‖<1)
    (summ : Summable (fun n : ℕ => (A^(n+2)).trace/((n:ℂ)+2))) :
    (1-A).det * Complex.exp A.trace =
      Complex.exp (-(∑' n : ℕ, (A^(n+2)).trace / ((n:ℂ)+2))) := by
  let a := fun n : ℕ => (A^(n+1)).trace/((n:ℂ)+1)
  have tail (n : ℕ) : a (n+1) = (A^(n+2)).trace/((n:ℂ)+2) := by
    dsimp only [a]; rw [Nat.cast_add,Nat.cast_one,show (n:ℂ)+1+1=(n:ℂ)+2 by ring]
  have h := (summable_nat_add_iff 1).mp (show Summable (fun n => a (n+1)) by simpa only [tail] using summ)
  have sum := h.tsum_eq_zero_add
  simp only [tail, a, zero_add,Nat.cast_zero,pow_one,div_one] at sum
  rw [twoBand_contractive_det_series _ small,←Complex.exp_add,sum]
  congr 1; ring

/-- Joint cutoff and parameter convergence on a contractive neighborhood.
The external parameter may approach its base point at any rate as the
section expands. A common summable bound on the product of row and column
norms suffices. -/
theorem varying_regularized_sections {J : Type*} {l : Filter J} {s : J → Finset I}
    (hs : Tendsto s l atTop) {A : J → H →L[ℂ] H} {A₀ : H →L[ℂ] H}
    (hA : Tendsto A l (𝓝 A₀)) {ρ : ℝ} (hρ : 0≤ρ) (small : ρ<1) (radius : ∀ᶠ j in l, ‖A j‖≤ρ)
    {d : I → ℝ} (hd : Summable d) (d0 : ∀ i, 0≤d i)
    (hdom : ∀ᶠ j in l, ∀ i, ‖(A j).adjoint (b i)‖*‖(A j) (b i)‖≤d i) :
    Tendsto (fun j => (1-schurSection b (s j) (A j)).det * Complex.exp (schurSection b (s j) (A j)).trace) l
      (𝓝 (Complex.exp (-(∑' n : ℕ,hsPowerTrace b A₀ n / ((n:ℂ)+2))))) := by
  let N := fun j => schurSection b (s j) (A j)
  let f := fun j (n : ℕ) => ((N j)^(n+2)).trace/((n:ℂ)+2)
  let D := ∑' i,d i
  have D0 : 0≤D := tsum_nonneg d0
  have sc := (summable_geometric_of_lt_one hρ small).mul_right D
  have pr (n : ℕ) (i : I) : Tendsto (fun j => projected b (s j) (A j) ((A j) (b i)) n) l
      (𝓝 ((A₀^n) (A₀ (b i)))) := by
    induction n with
    | zero => simpa only [projected,pow_zero,ContinuousLinearMap.one_apply] using
        projected_filter b hs (eval_tendsto hA (tendsto_const_nhds (x:=b i)))
    | succ n ih =>
      rw [pow_succ',ContinuousLinearMap.mul_apply]
      exact projected_filter b hs (eval_tendsto hA ih)
  have diag (n : ℕ) (i : I) : Tendsto (fun j => diagonal b (s j) (A j) n i) l
      (𝓝 (inner ℂ (A₀.adjoint (b i)) ((A₀^n) (A₀ (b i))))) := by
    have adj := eval_tendsto (ContinuousLinearMap.adjoint.continuous.continuousAt.tendsto.comp hA) (tendsto_const_nhds (x:=b i))
    apply (adj.inner (𝕜:=ℂ) (pr n i)).congr'
    filter_upwards [hs.eventually (eventually_ge_atTop ({i}:Finset I))] with j hj
    exact (if_pos (hj (Finset.mem_singleton_self i))).symm
  have estimate : ∀ᶠ j in l, ∀ (n : ℕ) (i : I), ‖diagonal b (s j) (A j) n i‖≤ρ^n*d i := by
    filter_upwards [radius,hdom] with j hr hj
    intro n i
    unfold diagonal
    split_ifs
    · apply (norm_inner_le_norm _ _).trans
      apply (mul_le_mul_of_nonneg_left (projected_bound b _ _ _ n) (norm_nonneg _)).trans
      rw [←mul_assoc,mul_comm _ (‖A j‖^n),mul_assoc]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hr n) (hj i) (by positivity) (pow_nonneg hρ _)
    · rw [norm_zero]; exact mul_nonneg (pow_nonneg hρ _) (d0 _)
  have lim (n : ℕ) : Tendsto (fun j => f j n) l (𝓝 (hsPowerTrace b A₀ n/((n:ℂ)+2))) := by
    have t := tendsto_tsum_of_dominated_convergence (hd.mul_left (ρ^n)) (diag n) (estimate.mono fun j hj => hj n)
    simpa only [diagonal_trace] using t.div_const ((n:ℂ)+2)
  have bd : ∀ᶠ j in l, ∀ n : ℕ, ‖f j n‖≤ρ^n*D := by
    filter_upwards [estimate] with j hj
    intro n
    have hn : 1≤‖(n:ℂ)+2‖ := by
      rw [←Nat.cast_ofNat (R:=ℂ) (n:=2),←Nat.cast_add,Complex.norm_natCast]
      exact_mod_cast Nat.le_add_left 1 (n+1)
    dsimp only [f,N]
    rw [norm_div]
    apply (div_le_self (norm_nonneg _) hn).trans
    have su := (hd.mul_left (ρ^n)).of_nonneg_of_le (fun i => norm_nonneg _) (hj n)
    rw [←diagonal_trace,show ρ^n*D=∑' i,ρ^n*d i by rw [tsum_mul_left]]
    exact (norm_tsum_le_tsum_norm su).trans (su.tsum_le_tsum (hj n) (hd.mul_left _))
  have all := tendsto_tsum_of_dominated_convergence sc lim bd
  apply (Complex.continuous_exp.continuousAt.tendsto.comp all.neg).congr'
  filter_upwards [radius,bd] with j hj hb
  apply (regularized_trace_factor (N j) ((schur_section_opnorm b _ _).trans_lt (hj.trans_lt small)) _).symm
  exact (sc.of_nonneg_of_le (fun n => norm_nonneg (f j n)) hb).of_norm


omit [DecidableEq I] in
private theorem locally_uniform_of_joint {Z : Type*} [TopologicalSpace Z]
    {U : Set Z} {F : Finset I → Z → ℂ} {G : Z → ℂ}
    (point : ∀ z∈U, Tendsto (fun s => F s z) atTop (𝓝 (G z)))
    (joint : ∀ z∈U, Tendsto (fun p : Finset I × Z => F p.1 p.2) (atTop ×ˢ 𝓝[U] z) (𝓝 (G z))) :
    TendstoLocallyUniformlyOn F G atTop U := by
  intro u hu z hz
  obtain ⟨ε,hε,ent⟩ := Metric.mem_uniformity_dist.mp hu
  have near := Metric.tendsto_nhds.mp (joint z hz) (ε/3) (by positivity)
  obtain ⟨S,hS,V,hV,hSV⟩ := Filter.mem_prod_iff.mp near
  refine ⟨V∩U,inter_mem hV self_mem_nhdsWithin,?_⟩
  filter_upwards [hS] with s hs
  intro y hy
  have nearG := le_of_tendsto ((point y hy.2).dist (tendsto_const_nhds (x:=G z)))
    (Filter.Eventually.mono hS (fun t ht => (hSV (show (t,y)∈S ×ˢ V from ⟨ht,hy.1⟩)).le))
  apply ent
  have D := hSV (show (s,y)∈S ×ˢ V from ⟨hs,hy.1⟩)
  change dist (F s y) (G z) < ε/3 at D
  exact (dist_triangle (G y) (G z) (F s y)).trans_lt (by rw [dist_comm (G z) (F s y)]; linarith)

/-- Local uniform convergence on a parameter domain, including complex
two-source bidiscs. The hypotheses are operator-norm continuity, a uniform
strict contraction and one summable row-column majorant along that domain.
The limit is the ordinary Fredholm determinant of the exponential correction. -/
theorem locally_uniform_regularized_sections {Z : Type*} [TopologicalSpace Z]
    {U : Set Z} {A : Z → H →L[ℂ] H} (cont : ContinuousOn A U)
    {ρ : ℝ} (hρ : 0≤ρ) (hρ1 : ρ<1) (radius : ∀ z∈U, ‖A z‖≤ρ)
    (square : ∀ z∈U, Summable (fun i => ‖A z (b i)‖^2))
    {d : I → ℝ} (hd : Summable d) (d0 : ∀ i, 0≤d i)
    (dom : ∀ z∈U, ∀ i, ‖(A z).adjoint (b i)‖*‖(A z) (b i)‖≤d i) :
    TendstoLocallyUniformlyOn
      (fun (s : Finset I) z => (1-schurSection b s (A z)).det*Complex.exp (schurSection b s (A z)).trace)
      (fun z => schurNuclearDet (fun i => (A z).adjoint (b i)) (correctionColumn b (A z))) atTop U := by
  apply locally_uniform_of_joint
  · intro z hz
    rw [corrected_fredholm_log b _ ((radius z hz).trans_lt hρ1) (square z hz)]
    exact (hilbert_schmidt_regularized_sections b _ ((radius z hz).trans_lt hρ1) (square z hz)).2
  · intro z hz
    rw [corrected_fredholm_log b _ ((radius z hz).trans_lt hρ1) (square z hz)]
    have mem : ∀ᶠ p : Finset I × Z in atTop ×ˢ 𝓝[U] z, p.2∈U :=
      tendsto_snd.eventually self_mem_nhdsWithin
    exact varying_regularized_sections b tendsto_fst ((cont z hz).tendsto.comp tendsto_snd) hρ hρ1
      (mem.mono (fun p hp => radius p.2 hp)) hd d0 (mem.mono fun p hp => dom p.2 hp)


section Cauchy
open Set Metric

omit [DecidableEq I] in
/-- Mixed two-probe derivatives commute with finite sections. Each
finite-section family is holomorphic in the second variable, and its first
derivative in that variable is holomorphic in the first. Cauchy's bound on
compact products supplies the uniformity in the other probe. -/
theorem mixed_derivative_sections {X Y : Set ℂ} (hX : IsOpen X) (hY : IsOpen Y)
    {F : Finset I → ℂ × ℂ → ℂ} {G : ℂ × ℂ → ℂ}
    (uniform : TendstoLocallyUniformlyOn F G atTop (X ×ˢ Y))
    (holY : ∀ s x, x∈X → DifferentiableOn ℂ (fun y => F s (x,y)) Y)
    (holXY : ∀ s y, y∈Y → DifferentiableOn ℂ (fun x => deriv (fun v => F s (x,v)) y) X)
    {x y : ℂ} (hx : x∈X) (hy : y∈Y) :
    Tendsto (fun s => deriv (fun u => deriv (fun v => F s (u,v)) y) x) atTop
      (𝓝 (deriv (fun u => deriv (fun v => G (u,v)) y) x)) := by
  have gy (u : ℂ) (hu : u∈X) : DifferentiableOn ℂ (fun v => G (u,v)) Y :=
    (uniform.comp (fun v => (u,v)) (fun _ hv => ⟨hu,hv⟩) (continuous_const.prodMk continuous_id).continuousOn).differentiableOn
      (Eventually.of_forall fun s => holY s u hu) hY
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp (hY.mem_nhds hy)
  have der : TendstoLocallyUniformlyOn (fun s u => deriv (fun v => F s (u,v)) y)
      (fun u => deriv (fun v => G (u,v)) y) atTop X := by
    apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hX).mpr
    intro K hK cK
    have sK : K ×ˢ sphere y r ⊆ X ×ˢ Y := Set.prod_mono hK (sphere_subset_closedBall.trans hsub)
    have t := (tendstoLocallyUniformlyOn_iff_forall_isCompact (hX.prod hY)).mp uniform _ sK (cK.prod (isCompact_sphere y r))
    rw [Metric.tendstoUniformlyOn_iff] at t ⊢
    intro ε hε
    filter_upwards [t (ε*r) (mul_pos hε hr)] with s hs u hu
    have fY := holY s u (hK hu)
    have gY := gy u (hK hu)
    rw [dist_eq_norm,← Complex.cderiv_eq_deriv hY gY hr hsub,← Complex.cderiv_eq_deriv hY fY hr hsub]
    have difference (w : ℂ) (hw : w∈sphere y r) : ‖G (u,w)-F s (u,w)‖ < ε*r := by
      simpa only [dist_eq_norm] using hs (u,w) ⟨hu,hw⟩
    simpa only [mul_div_cancel_right₀ _ hr.ne'] using
      Complex.norm_cderiv_sub_lt hr difference
        (gY.continuousOn.mono (sphere_subset_closedBall.trans hsub))
        (fY.continuousOn.mono (sphere_subset_closedBall.trans hsub))
  exact (der.deriv (Eventually.of_forall fun s => holXY s y hy) hX).tendsto_at hx

end Cauchy


end UV.WilsonSoft
