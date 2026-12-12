import UV.GaussianSymbol
import UV.ContinuationSectorPlane

noncomputable section
namespace UV.PairPlane
open MeasureTheory MeasureTheory.Measure Set Metric Real Filter
open scoped RealInnerProductSpace Topology ComplexConjugate
variable {d : ℕ} {L t x : ℝ}

open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def A (j : ℕ) := (j.factorial:ℝ)*3^j*((j+1).factorial:ℝ)*exp 2
def C (n : ℕ) := ∑ i ∈ Finset.range (n+1), (n.choose i:ℝ)*A (n-i)
def G (s : ℝ) (x : E) := exp (-(s^2*‖x‖^2))

theorem unit_bound (j : ℕ) (p : E) :
    (1+‖p‖)*‖iteratedFDeriv ℝ j (G 1) p‖ ≤ A j * exp (-‖p‖^2/2) := by
  have hi := GaussianSymbol.gaussian_derivative_bound 1 j p
  norm_num at hi
  have ho : 1+‖p‖ ≤ 2+‖p‖^2/2 := by nlinarith [sq_nonneg (‖p‖-1)]
  have hfac := (div_le_iff₀ (by positivity : 0 < ((j+1).factorial:ℝ))).mp
    (pow_div_factorial_le_exp (2+‖p‖^2/2) (by positivity) (j+1))
  have hp := (pow_le_pow_left₀ (by positivity) ho (j+1)).trans hfac
  unfold G
  norm_num
  refine (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 1+‖p‖)).trans ?_
  calc
    _ = (j.factorial:ℝ)*3^j*(1+‖p‖)^(j+1)*exp (-‖p‖^2) := by rw [mul_pow,pow_succ]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp
      (by positivity : 0 ≤ (j.factorial:ℝ)*3^j)) (exp_pos (-‖p‖^2)).le).trans_eq (by
        unfold A
        rw [show 2+‖p‖^2/2 = 2+ -‖p‖^2/2 + ‖p‖^2 by ring,exp_add,exp_add,exp_neg (‖p‖^2)]
        field_simp)

theorem scale_bound (j : ℕ) {s : ℝ} (hs : 0 < s) (p : E) :
    (1+s*‖p‖)*‖iteratedFDeriv ℝ j (G s) p‖ ≤ A j * exp (-(s^2*‖p‖^2)/2)*s^j := by
  let T := s • ContinuousLinearMap.id ℝ E
  have hn (p : E) : ‖T p‖ = s*‖p‖ := by
    change ‖s • p‖ = _
    rw [norm_smul,Real.norm_of_nonneg hs.le]
  have ht : ‖T‖ ≤ s := T.opNorm_le_bound hs.le (fun x => (hn x).le)
  have he : (G (E:=E) s) = G 1 ∘ T := by
    ext x
    simp [G,hn,mul_pow]
  have hg : ContDiff ℝ ∞ (G (E:=E) 1) := Real.contDiff_exp.comp ((contDiff_const.mul (contDiff_norm_sq ℝ)).neg)
  rw [he,T.iteratedFDeriv_comp_right hg p (by exact_mod_cast le_top : (j:WithTop ℕ∞) ≤ ∞)]
  have h := (iteratedFDeriv ℝ j (G 1) (T p)).norm_compContinuousLinearMap_le (fun _ => T)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1+s*‖p‖)).trans
  have hu := unit_bound j (T p)
  rw [hn,mul_pow] at hu
  rw [←mul_assoc]
  exact mul_le_mul hu (pow_le_pow_left₀ (norm_nonneg _) ht _) (by positivity)
    ((by positivity : 0 ≤ (1+s*‖p‖)*‖iteratedFDeriv ℝ j (G 1) (T p)‖).trans hu)

theorem numerator_bound (ε : SectorPlane.UnitVector E) {e : ℕ} (he : e ≤ 1)
    {s : ℝ} (hs : 0 < s) (p : E) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun y => ⟪ε.val,y⟫^e) p‖ ≤ s^i/s^e * (1+s*‖p‖) := by
  interval_cases e
  · cases i with
    | zero => simp [norm_iteratedFDeriv_zero,mul_nonneg hs.le (norm_nonneg p)]
    | succ i => simp only [pow_zero,iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero]; positivity
  simp only [pow_one]
  let T := innerSL ℝ ε.val
  have hn : ‖T‖ ≤ 1 := T.opNorm_le_bound zero_le_one (fun y => by
    simpa [T,ε.property] using abs_real_inner_le_norm ε.val y)
  change ‖iteratedFDeriv ℝ i (⇑T) p‖ ≤ _
  cases i with
  | zero =>
    rw [norm_iteratedFDeriv_zero,pow_zero]
    apply (T.le_opNorm p).trans
    apply (mul_le_mul_of_nonneg_right hn (norm_nonneg _)).trans
    field_simp
    linarith
  | succ i =>
    rw [← norm_iteratedFDeriv_fderiv,show fderiv ℝ (⇑T) = fun _ => T from
      funext fun _ => T.hasFDerivAt.fderiv]
    cases i with
    | zero =>
      rw [norm_iteratedFDeriv_zero,pow_one,div_self hs.ne',one_mul]
      exact hn.trans (le_add_of_nonneg_right (by positivity))
    | succ i =>
      simp only [iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero]
      positivity


theorem orbital_sqrt (ε : SectorPlane.UnitVector E) {e : ℕ} (he : e ≤ 1)
    {s : ℝ} (hs : 0 < s) (p : E) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => ⟪ε.val,y⟫^e*G s y) p‖ ≤
      C n * (s^n/s^e) * exp (-(s^2*‖p‖^2)/2) := by
  have hL : ContDiff ℝ ∞ (fun y => ⟪ε.val,y⟫^e) := (innerSL ℝ ε.val).contDiff.pow _
  have hg : ContDiff ℝ ∞ (G (E:=E) s) :=
    Real.contDiff_exp.comp ((contDiff_const.mul (contDiff_norm_sq ℝ)).neg)
  apply (norm_iteratedFDeriv_mul_le hL hg p (by exact_mod_cast le_top : (n:WithTop ℕ∞) ≤ ∞)).trans
  unfold C
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (numerator_bound ε he hs p i)
    (Nat.cast_nonneg (n.choose i))) (norm_nonneg _)).trans ?_
  rw [←mul_assoc, mul_assoc _ (1+s*‖p‖)]
  refine (mul_le_mul_of_nonneg_left (scale_bound (n-i) hs p) (by positivity :
    0 ≤ (n.choose i:ℝ)*(s^i/s^e))).trans_eq ?_
  rw [show s^n = s^i*s^(n-i) by rw [←pow_add,Nat.add_sub_of_le hin]]
  ring

/-- Operator norm, uniform in all unit polarizations and all positive gaps. -/
theorem orbital_gaussian (ε : SectorPlane.UnitVector E) {e : ℕ} (he : e ≤ 1)
    {u : ℝ} (hu : 0 < u) (p : E) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => ⟪ε.val,y⟫^e*exp (-(u*‖y‖^2))) p‖ ≤
      C n * u^(((n:ℝ)-e)/2) * exp (-(u*‖p‖^2)/2) := by
  have hb := orbital_sqrt ε he (sqrt_pos.mpr hu) p n
  unfold G at hb
  rw [sq_sqrt hu.le] at hb
  rw [sub_div,Real.rpow_sub hu,show (n:ℝ)/2=1/2*n by ring,
    show (e:ℝ)/2=1/2*e by ring,Real.rpow_mul_natCast hu.le,Real.rpow_mul_natCast hu.le,
    ←sqrt_eq_rpow]
  exact hb

theorem marked_gaussian (ε : SectorPlane.UnitVector E) {e : ℕ} (he : e ≤ 1)
    {u : ℝ} (hu : 0 < u) (p : E) {n : ℕ} (q : Fin n → E) :
    ‖iteratedFDeriv ℝ n (fun y => ⟪ε.val,y⟫^e*exp (-(u*‖y‖^2))) p q‖ ≤
      C n * u^(((n:ℝ)-e)/2) * exp (-(u*‖p‖^2)/2) * ∏ i, ‖q i‖ :=
  (ContinuousMultilinearMap.le_opNorm _ q).trans
    (mul_le_mul_of_nonneg_right (orbital_gaussian ε he hu p n) (by positivity))

end UV.PairPlane
