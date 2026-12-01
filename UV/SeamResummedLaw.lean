import UV.NeutralTipChargeTaylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Normed.Group.Tannery

/-! Positive odd-hop resummation for the neutral finite slab. The input
cost laws may have correlated chord currents and Coulomb terms. -/
noncomputable section
namespace UV.SeamResummed
open Real MeasureTheory Set Filter UV.NeutralTipCharge
open scoped Topology ENNReal NNReal

def hopWeight (z : ℝ) (n : ℕ) := z^(2*n+1)/((2*n+1).factorial:ℝ)

theorem hop_mass (z : ℝ) : HasSum (hopWeight z) (sinh z) := Real.hasSum_sinh z

theorem hop_tail_sum (z : ℝ) : HasSum (fun n => hopWeight z n*((2*n+1:ℕ):ℝ)) (z*cosh z) := by
  apply ((Real.hasSum_cosh z).mul_left z).congr_fun
  intro n
  rw [hopWeight,pow_succ,Nat.factorial_succ,Nat.cast_mul]
  push_cast
  field_simp

private theorem weight_nonneg {z : ℝ} (hz : 0≤z) (n : ℕ) : 0≤hopWeight z n := by unfold hopWeight; positivity

/-- The polynomial h²¹ from the Cauchy bound on h chord currents can be
summed against every finite exponential-series parameter. -/
theorem weighted_hop_budget {z : ℝ} (hz : 0≤z) (a : ℕ) :
    Summable (fun n => hopWeight z n*((2*n+1:ℕ):ℝ)^a) := by
  apply (hop_mass (z*2^a)).summable.of_nonneg_of_le (fun n => mul_nonneg (weight_nonneg hz n) (by positivity))
  intro n
  let h := 2*n+1
  have hn (k : ℕ) : k≤2^k := by
    induction k with
    | zero => norm_num
    | succ k ih => rw [pow_succ]; have := Nat.one_le_two_pow (n:=k); omega
  have H : (h:ℝ)≤2^h := by exact_mod_cast hn h
  change (z^h/(h.factorial:ℝ))*(h:ℝ)^a≤(z*2^a)^h/(h.factorial:ℝ)
  rw [div_mul_eq_mul_div,mul_pow,←pow_mul, Nat.mul_comm a h,pow_mul]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) H a) (pow_nonneg hz h)) (by positivity)

private def normalizedWeight (z : ℝ) (n : ℕ) := hopWeight z n/sinh z
def oddLaw (z : ℝ) (μ : ℕ→Measure ℝ≥0) := Measure.sum (fun n => ENNReal.ofReal (normalizedWeight z n) • μ n)

private theorem normalized_mass {z : ℝ} (hz : 0<z) :
    HasSum (normalizedWeight z) 1 := by
  simpa [normalizedWeight,(Real.sinh_pos_iff.mpr hz).ne'] using (hop_mass z).div_const (sinh z)

private theorem normalized_nonneg {z : ℝ} (hz : 0<z) (n : ℕ) : 0≤normalizedWeight z n :=
  div_nonneg (weight_nonneg hz.le n) (Real.sinh_pos_iff.mpr hz).le

theorem odd_law_probability {z : ℝ} (hz : 0<z) (μ : ℕ→Measure ℝ≥0) [∀ n,IsProbabilityMeasure (μ n)] :
    IsProbabilityMeasure (oddLaw z μ) := by
  constructor
  rw [oddLaw,Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
  rw [←ENNReal.ofReal_tsum_of_nonneg (normalized_nonneg hz) (normalized_mass hz).summable,(normalized_mass hz).tsum_eq,ENNReal.ofReal_one]

private theorem odd_real {z : ℝ} (hz : 0<z) (μ : ℕ→Measure ℝ≥0) [∀ n,IsProbabilityMeasure (μ n)]
    (s : Set ℝ≥0) (hs : MeasurableSet s) :
    (oddLaw z μ).real s = ∑' n,normalizedWeight z n*(μ n).real s := by
  have nn (n) : 0≤normalizedWeight z n*(μ n).real s := mul_nonneg (normalized_nonneg hz n) measureReal_nonneg
  have sm := (normalized_mass hz).summable.of_nonneg_of_le nn (fun n => mul_le_of_le_one_right (normalized_nonneg hz n) measureReal_le_one)
  rw [measureReal_def,oddLaw,Measure.sum_apply _ hs]
  have one (n) : (ENNReal.ofReal (normalizedWeight z n) • μ n) s=ENNReal.ofReal (normalizedWeight z n * (μ n).real s) := by
    rw [Measure.smul_apply,smul_eq_mul,ENNReal.ofReal_mul (normalized_nonneg hz n),measureReal_def,ENNReal.ofReal_toReal (measure_ne_top (μ n) s)]
  simp_rw [one]
  exact congrArg ENNReal.toReal (ENNReal.ofReal_tsum_of_nonneg nn sm).symm |>.trans (ENNReal.toReal_ofReal (tsum_nonneg nn))

/-- Fixed-order tails and a time-uniform polynomial majorant give the
exact tail of the probability-normalized odd Dyson mixture. -/
theorem odd_law_tail {z D C : ℝ} (hz : 0<z) (μ : ℕ→Measure ℝ≥0) [∀ n,IsProbabilityMeasure (μ n)]
    (limit : ∀ n,Tendsto (fun t : ℝ => t^10*(μ n).real {x | t<(x:ℝ)}) atTop (𝓝 (((2*n+1:ℕ):ℝ)*D)))
    (budget : ∀ n,∀ t:ℝ,1≤t → t^10*(μ n).real {x | t<(x:ℝ)}≤C*((2*n+1:ℕ):ℝ)^21) :
    Tendsto (fun t : ℝ => t^10*(oddLaw z μ).real {x | t<(x:ℝ)}) atTop (𝓝 (z*cosh z*D/sinh z)) := by
  have major := ((weighted_hop_budget hz.le 21).mul_left (C/sinh z))
  have target := ((hop_tail_sum z).mul_right D).div_const (sinh z)
  have eq (n : ℕ) : normalizedWeight z n*(((2*n+1:ℕ):ℝ)*D)=hopWeight z n*((2*n+1:ℕ):ℝ)*D/sinh z := by unfold normalizedWeight; ring
  have H := tendsto_tsum_of_dominated_convergence major (fun n => (limit n).const_mul (normalizedWeight z n)) (by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
    intro n
    rw [Real.norm_of_nonneg (mul_nonneg (normalized_nonneg hz n) (mul_nonneg (by positivity) measureReal_nonneg))]
    apply (mul_le_mul_of_nonneg_left (budget n t ht) (normalized_nonneg hz n)).trans_eq
    dsimp [normalizedWeight];ring)
  simp_rw [eq] at H
  rw [target.tsum_eq] at H
  apply H.congr
  intro t
  rw [odd_real hz μ {x : ℝ≥0 | t<(x:ℝ)} (measurableSet_lt measurable_const (measurable_subtype_coe : Measurable (fun x : ℝ≥0 => (x:ℝ)))),←tsum_mul_left]
  exact tsum_congr fun n => by ring

/-- The mass factor restores the unnormalized finite-slab amplitude with
the manuscript's exact tenth-order logarithmic coefficient. -/
theorem odd_slab_charge_log {z D C : ℝ} (hz : 0<z) (mT : ℝ) (μ : ℕ→Measure ℝ≥0) [∀ n,IsProbabilityMeasure (μ n)]
    (limit : ∀ n,Tendsto (fun t : ℝ => t^10*(μ n).real {x | t<(x:ℝ)}) atTop (𝓝 (((2*n+1:ℕ):ℝ)*D)))
    (budget : ∀ n,∀ t:ℝ,1≤t → t^10*(μ n).real {x | t<(x:ℝ)}≤C*((2*n+1:ℕ):ℝ)^21) :
    let ν := oddLaw z μ
    let mass := exp (-mT)*sinh z
    let F := fun u : ℝ => mass*∫ x : ℝ≥0, exp (-(u*(x:ℝ))) ∂ν
    (∀ u : ℝ,0≤u → 0≤F u ∧ F u≤mass) ∧
    Tendsto (fun u : ℝ => (F u-mass*chargeMomentPolynomial ν (fun x : ℝ≥0 => (x:ℝ)) u)/(u^10*log (1/u)))
      (𝓝[>] 0) (𝓝 (exp (-mT)*D*z*cosh z/(Nat.factorial 9:ℝ))) := by
  intro ν mass F
  letI : IsProbabilityMeasure ν := odd_law_probability hz μ
  have lim := odd_law_tail hz μ limit budget
  have M0 : 0≤mass := mul_nonneg (exp_pos _).le (sinh_pos_iff.mpr hz).le
  constructor
  · intro u hu
    refine ⟨mul_nonneg M0 (integral_nonneg fun _ => (exp_pos _).le),?_⟩
    apply mul_le_of_le_one_right M0
    have bd (x : ℝ≥0) : exp (-(u*(x:ℝ)))≤1 := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hu x.2))
    have hi : Integrable (fun x : ℝ≥0 => exp (-(u*(x:ℝ)))) ν :=
      (integrable_const (1:ℝ)).mono' (by fun_prop) (.of_forall fun x => by rw [Real.norm_of_nonneg (exp_pos _).le]; exact bd x)
    simpa using integral_mono hi (integrable_const (μ:=ν) (1:ℝ)) bd
  · have H := (charge_log_coefficient ν (measurable_subtype_coe : Measurable (fun x : ℝ≥0 => (x:ℝ))) (fun x => x.2) lim).const_mul mass
    have eq : mass*((z*cosh z*D/sinh z)/(Nat.factorial 9:ℝ))=exp (-mT)*D*z*cosh z/(Nat.factorial 9:ℝ) := by
      dsimp [mass]; field_simp [(sinh_pos_iff.mpr hz).ne']
    rw [eq] at H
    exact H.congr fun u => by rw [←mul_div_assoc,mul_sub]; rfl

/-- Integrating the normalized measure and restoring its total mass gives
exactly the positive odd Duhamel sum of the individual cost transforms. -/
theorem odd_slab_laplace_sum {z : ℝ} (hz : 0 < z) (mT : ℝ)
    (μ : ℕ → Measure ℝ≥0) [∀ n, IsProbabilityMeasure (μ n)] {u : ℝ} (hu : 0 ≤ u) :
    exp (-mT) * sinh z * (∫ x : ℝ≥0, exp (-(u*(x:ℝ))) ∂oddLaw z μ) =
      exp (-mT) * ∑' n, hopWeight z n * ∫ x : ℝ≥0, exp (-(u*(x:ℝ))) ∂μ n := by
  letI : IsProbabilityMeasure (oddLaw z μ) := odd_law_probability hz μ
  have hi : Integrable (fun x : ℝ≥0 => exp (-(u*(x:ℝ)))) (oddLaw z μ) :=
    (integrable_const (1:ℝ)).mono' (by fun_prop) (.of_forall fun x => by
      rw [Real.norm_of_nonneg (exp_pos _).le]
      exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hu x.2)))
  rw [mul_assoc, oddLaw, integral_sum_measure hi, ←tsum_mul_left]
  congr 1
  apply tsum_congr
  intro n
  rw [integral_smul_measure, ENNReal.toReal_ofReal (normalized_nonneg hz n), smul_eq_mul,
    normalizedWeight, ←mul_assoc, mul_div_cancel₀ _ (sinh_pos_iff.mpr hz).ne']

private theorem iterated_const_factor (c : ℝ) (f : ℝ → ℝ) (k : ℕ) :
    iteratedDerivWithin k (fun u => c * f u) (Ici 0) =
      fun u => c * iteratedDerivWithin k f (Ici 0) u := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext u
    rw [iteratedDerivWithin_succ, ih, iteratedDerivWithin_succ, derivWithin_const_mul_field]

/-- Right Taylor derivatives of the physical mass-scaled mixture through
degree nine in squared charge. -/
theorem odd_slab_charge_jet {z D C : ℝ} (hz : 0 < z) (mT : ℝ)
    (μ : ℕ → Measure ℝ≥0) [∀ n, IsProbabilityMeasure (μ n)]
    (limit : ∀ n,Tendsto (fun t : ℝ => t^10*(μ n).real {x | t<(x:ℝ)}) atTop (𝓝 (((2*n+1:ℕ):ℝ)*D)))
    (budget : ∀ n,∀ t:ℝ,1≤t → t^10*(μ n).real {x | t<(x:ℝ)}≤C*((2*n+1:ℕ):ℝ)^21)
    (k : ℕ) (hk : k ≤ 9) :
    iteratedDerivWithin k
      (fun u : ℝ => exp (-mT) * sinh z * ∫ x : ℝ≥0, exp (-(u*(x:ℝ))) ∂oddLaw z μ) (Ici 0) 0 =
      exp (-mT) * sinh z * ((-1:ℝ)^k * ∫ x : ℝ≥0, (x:ℝ)^k ∂oddLaw z μ) := by
  letI : IsProbabilityMeasure (oddLaw z μ) := odd_law_probability hz μ
  have jet := laplace_charge_jet (oddLaw z μ) (measurable_subtype_coe : Measurable (fun x : ℝ≥0 => (x:ℝ)))
    (fun x => x.2) (odd_law_tail hz μ limit budget) k hk
  rw [iterated_const_factor]
  exact congrArg (fun a => exp (-mT) * sinh z * a) jet
end UV.SeamResummed
