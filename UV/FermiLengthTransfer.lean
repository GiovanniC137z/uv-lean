import UV.FermiLengthMoment
import UV.Subordination
import UV.SewnScalarLimit

/-! Positive paired subordination for the logarithm, with a bound
uniform down to zero spectral parameter. -/
noncomputable section
open Set Real MeasureTheory Filter
open scoped Topology
namespace UV.Length

def prefactor (l t : ℝ) := l/(2*√π) * t^(-(3/2):ℝ)
def gaussian (l t : ℝ) := exp (-l^2/(4*t))
def term (l t : ℝ) (n : ℕ) := gaussian ((n+1:ℝ)*l) t
def signed (l t : ℝ) (n : ℕ) := (-1:ℝ)^n * term l t n
def density (l t : ℝ) := prefactor l t * ∑' n, signed l t n

theorem gaussian_int {l : ℝ} (hl : 0 < l) (m : ℝ) :
    IntegrableOn (fun t => prefactor l t * gaussian l t * exp (-m^2*t)) (Ioi 0) := by
  refine IntegrableOn.congr_fun
    ((SewnScalar.w_integrable (show 0 < l^2/2 by positivity) one_ne_zero
      (by norm_num : (1:ℝ)<3/2) m).const_mul (l/(2*√π))) ?_ measurableSet_Ioi
  intro t _
  simp only [SewnScalar.w,prefactor,gaussian,sub_eq_add_neg,exp_add]
  rw [show -(l^2/2)*1^2/(2*t) = -l^2/(4*t) by ring]
  simp only [neg_mul]
  ring

theorem transfer {l : ℝ} (hl : 0 < l) {m : ℝ} (hm : 0 ≤ m) :
    (∫ t in Ioi (0:ℝ), prefactor l t * gaussian l t * exp (-m^2*t)) = exp (-l*m) := by
  let f := fun t => prefactor l t * gaussian l t * exp (-m^2*t)
  have s := integral_comp_mul_left_Ioi f 0 (sq_pos_of_pos hl)
  rw [mul_zero,smul_eq_mul,←div_eq_inv_mul] at s
  change (∫ t in Ioi (0:ℝ), f t) = _
  have e : (∫ t in Ioi (0:ℝ), f (l^2*t)) =
      (1/(l^2*(2*√π)))*(∫ t in Ioi (0:ℝ), oqedDensityCore (l*m) t) := by
    rw [←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    change 0 < t at ht
    dsimp only [f,prefactor,gaussian,oqedDensityCore]
    rw [mul_rpow (sq_nonneg l) ht.le,← rpow_natCast_mul hl.le,
      show (↑(2:ℕ):ℝ)* -(3/2) = -↑(3:ℕ) by norm_num,rpow_neg hl.le,rpow_natCast,
      show -l^2/(4*(l^2*t)) = -(1/(4*t)) by field_simp,
      show -m^2*(l^2*t) = -((l*m)^2*t) by ring,sub_eq_add_neg,exp_add]
    rw [show (-(3:ℝ)/2) = -(3/2) by ring]
    field_simp
  rw [← (eq_div_iff (sq_pos_of_pos hl).ne').mp s,e,oqedDensityCore_integral (mul_nonneg hl.le hm)]
  rw [neg_mul]
  field_simp

theorem term_antitone (l : ℝ) {t : ℝ} (ht : 0 < t) : Antitone (term l t) := by
  intro i j hij
  apply exp_le_exp.mpr
  refine div_le_div_of_nonneg_right (neg_le_neg ?_) (by positivity)
  rw [mul_pow,mul_pow]
  gcongr

private theorem bounds {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hd : Antitone a) (N : ℕ) :
    0 ≤ ∑ i ∈ Finset.range N, (-1:ℝ)^i * a i ∧
    ∑ i ∈ Finset.range N, (-1:ℝ)^i * a i ≤ a 0 := by
  induction N generalizing a with
  | zero => simpa using ha 0
  | succ N ih =>
    obtain ⟨p,q⟩ := ih (a:=fun n => a (n+1)) (fun _ => ha _) (fun _ _ e => hd (Nat.succ_le_succ e))
    rw [Finset.sum_range_succ']
    simp only [pow_succ,mul_neg,mul_one,neg_mul,Finset.sum_neg_distrib,pow_zero,one_mul]
    constructor
    · linarith [hd (show 0 ≤ (0:ℕ)+1 by decide)]
    linarith

theorem density_bound {l t : ℝ} (hl : 0 < l) (ht : 0 < t) :
    0 ≤ density l t ∧ density l t ≤ prefactor l t * gaussian l t := by
  have hp : 0 ≤ prefactor l t := by unfold prefactor; positivity
  by_cases h : Summable (signed l t)
  · have B (N : ℕ) := bounds (fun i => (exp_pos _).le) (term_antitone l ht) N
    refine ⟨mul_nonneg hp (ge_of_tendsto h.hasSum.tendsto_sum_nat
      (.of_forall fun n => (B n).1)),mul_le_mul_of_nonneg_left ?_ hp⟩
    have he : term l t 0 = gaussian l t := by simp [term]
    rw [←he]
    exact le_of_tendsto h.hasSum.tendsto_sum_nat (.of_forall fun n => (B n).2)
  simp only [density,tsum_eq_zero_of_not_summable h,mul_zero,le_refl,true_and]
  exact mul_nonneg hp (exp_pos _).le

theorem signed_summable {l t : ℝ} (hl : 0 < l) (ht : 0 < t) : Summable (signed l t) := by
  have hq : ‖exp (-l^2/(4*t))‖ < 1 := by
    rw [Real.norm_of_nonneg (exp_pos _).le,exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)
  refine Summable.of_norm_bounded (summable_geometric_of_norm_lt_one hq) (fun n => ?_)
  simp only [signed,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,term,gaussian,
    norm_of_nonneg (exp_pos _).le,←exp_nat_mul, exp_le_exp]
  field_simp
  nlinarith [sq_nonneg (n:ℝ)]

theorem measurable_density {l : ℝ} (hl : 0 < l) :
    AEStronglyMeasurable (density l) (volume.restrict (Ioi 0)) := by
  unfold density
  refine ((by unfold prefactor; fun_prop : Measurable (prefactor l)).aestronglyMeasurable).mul
    (aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset ℕ))
      (f:=fun s t => ∑ n ∈ s, signed l t n) (fun s => ?_) ?_)
  · apply Measurable.aestronglyMeasurable
    unfold signed term gaussian
    fun_prop
  filter_upwards [ae_restrict_mem (s:=Ioi (0:ℝ)) measurableSet_Ioi] with t ht
  exact (signed_summable hl ht).hasSum

end UV.Length
