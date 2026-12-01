import UV.NeutralTipHoppingQuotient
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian

/-! Ordinary real-charge regularity at the neutral-tip threshold. -/
noncomputable section
namespace UV.NeutralTipCharge
open MeasureTheory Filter Real Set Polynomial
open scoped Topology Asymptotics

private theorem log_remainder_order_nineteen {R : ℝ → ℝ} {K : ℝ}
    (h : Tendsto (fun e => R e/(e^20*log (1/e^2))) (𝓝[>] 0) (𝓝 K)) :
    Tendsto (fun e => R e/e^19) (𝓝[>] 0) (𝓝 0) := by
  have logsmall : Tendsto (fun e : ℝ => e*log (1/e^2)) (𝓝[>] 0) (𝓝 0) := by
    have H := (tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0:ℝ)<1)).const_mul (-2)
    simp only [Real.rpow_one,mul_zero] at H
    simpa only [one_div,log_inv,Real.log_pow] using H.congr (fun x => by ring)
  have he := h.mul logsmall
  rw [mul_zero] at he
  apply he.congr'
  have near : ∀ᶠ e : ℝ in 𝓝[>] 0, e < 1 := nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))
  filter_upwards [self_mem_nhdsWithin,near] with e he he1
  have ep : 0<e := he
  have ne : log (1/e^2) ≠ 0 := (Real.log_pos ((one_lt_div (sq_pos_of_pos ep)).mpr (pow_lt_one₀ ep.le he1 (by decide)))).ne'
  field_simp [ep.ne',ne]

/-- A finite order-twenty Peano approximation fails even from the positive
side if the nineteenth-order remainder vanishes and the twentieth-order
quotient diverges. No choice of polynomial coefficients can repair it. -/
theorem no_twentieth_peano_of_growth {F : ℝ → ℝ} (P : ℝ[X])
    (small : Tendsto (fun e => (F e-P.eval e)/e^19) (𝓝[>] 0) (𝓝 0))
    (grow : Tendsto (fun e => (F e-P.eval e)/e^20) (𝓝[>] 0) atTop) :
    ¬ ∃ Q : ℝ[X], Tendsto (fun e => (F e-Q.eval e)/e^20) (𝓝[>] 0) (𝓝 0) := by
  rintro ⟨Q,hQ⟩
  let p := Q-P
  have pk (n : ℕ) (hn : n≤20) : Tendsto (fun e => (F e-Q.eval e)/e^n) (𝓝[>] 0) (𝓝 0) := by
    have h := hQ.mul ((continuous_id.pow (20-n)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    rw [zero_mul] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with e he
    have ep : e≠0 := (show 0<e from he).ne'
    dsimp
    rw [show e^20=e^n*e^(20-n) by rw [←pow_add,Nat.add_sub_of_le hn]]
    field_simp
  have hz := tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))
  by_cases p0 : p=0
  · have eq : Q=P := sub_eq_zero.mp p0
    exact not_tendsto_atTop_of_tendsto_nhds (eq ▸ hQ) grow
  obtain ⟨B,hp,hB⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p0 0
  let k := p.rootMultiplicity 0
  have hval (e : ℝ) : Q.eval e-P.eval e=e^k*B.eval e := by
    calc _ = p.eval e := (eval_sub ..).symm
         _ = e^k*B.eval e := by rw [hp]; simp [k]
  have B0 : B.eval 0 ≠ 0 := by
    simpa only [map_zero,sub_zero,X_dvd_iff,coeff_zero_eq_eval_zero] using hB
  have hc := B.continuous.continuousAt.tendsto.comp hz
  by_cases low : k≤19
  · have hP := small.mul ((continuous_id.pow (19-k)).continuousAt.tendsto.comp hz)
    rw [zero_mul] at hP
    have h := hP.sub (pk k (by omega))
    rw [sub_zero] at h
    apply B0
    apply tendsto_nhds_unique hc
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with e he
    have ep : e≠0 := (show 0<e from he).ne'
    dsimp
    rw [show e^19=e^k*e^(19-k) by rw [←pow_add,Nat.add_sub_of_le low]]
    calc _ = (Q.eval e-P.eval e)/e^k := by field_simp; ring
         _ = B.eval e := by rw [hval]; field_simp
  · have high : 20 ≤ k := by omega
    have hr := hQ.add (((continuous_id.pow (k-20)).continuousAt.tendsto.comp hz).mul hc)
    refine not_tendsto_atTop_of_tendsto_nhds (hr.congr' ?_) grow
    filter_upwards [self_mem_nhdsWithin] with e he
    have ep : e≠0 := (show 0<e from he).ne'
    dsimp
    have fact := hval e
    rw [show e^k=e^20*e^(k-20) by rw [←pow_add,Nat.add_sub_of_le high]] at fact
    field_simp [ep]
    linarith only [fact]

private theorem peano_of_contDiffAt {F : ℝ → ℝ} (h : ContDiffAt ℝ 20 F 0) :
    ∃ Q : ℝ[X], Tendsto (fun e => (F e-Q.eval e)/e^20) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨U,hU,hF⟩ := h.contDiffOn (m := 20) le_rfl (by simp)
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hU
  let I := Metric.ball (0:ℝ) ε
  have hmem : (0:ℝ) ∈ I := Metric.mem_ball_self hε
  let c := fun i => (i.factorial:ℝ)⁻¹ * iteratedDerivWithin i F I 0
  let Q : ℝ[X] := ∑ i ∈ Finset.range 21, Polynomial.C (c i)*X^i
  have hQ (x : ℝ) : Q.eval x=taylorWithinEval F 20 I 0 x := by
    simp only [Q,eval_finset_sum,eval_mul,eval_C,eval_pow,eval_X,taylor_within_apply,sub_zero,smul_eq_mul,c]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have H := taylor_isLittleO (n := 20) (convex_ball (0:ℝ) ε) hmem (hF.mono hsub)
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds _ hε)] at H
  refine ⟨Q,?_⟩
  apply (Asymptotics.isLittleO_iff_tendsto' (by
    filter_upwards [self_mem_nhdsWithin] with e he
    exact fun hh => False.elim (pow_ne_zero 20 (show 0<e from he).ne' hh))).mp
  simpa only [hQ,sub_zero] using H.mono (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))

private theorem no_twenty_of_charge_expansion {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A : Ω → ℝ} {F : ℝ → ℝ} {s K : ℝ}
    (grow : Tendsto (fun e => (F e-s*chargeMomentPolynomial μ A (e^2))/e^20) (𝓝[>] 0) atTop)
    (loglim : Tendsto (fun e => (F e-s*chargeMomentPolynomial μ A (e^2))/(e^20*log (1/e^2))) (𝓝[>] 0) (𝓝 K)) :
    (¬ ∃ Q : ℝ[X], Tendsto (fun e => (F e-Q.eval e)/e^20) (𝓝[>] 0) (𝓝 0)) ∧
      ¬ ContDiffAt ℝ 20 F 0 := by
  let P : ℝ[X] := C s * ∑ k ∈ Finset.range 10,
    (-(X^2))^k * C (k.factorial : ℝ)⁻¹ * C (∫ ω, A ω^k ∂μ)
  have evalP (e : ℝ) : P.eval e=s*chargeMomentPolynomial μ A (e^2) := by
    simp only [P,chargeMomentPolynomial,eval_mul,eval_C,eval_finset_sum,eval_pow,eval_neg,eval_X,div_eq_mul_inv]
  have R := log_remainder_order_nineteen loglim
  have no := no_twentieth_peano_of_growth (F := F) P (by simpa only [evalP] using R) (by simpa only [evalP] using grow)
  exact ⟨no,fun hc => no (peano_of_contDiffAt hc)⟩

/-- The normalized first hopping derivative inherits the same impossibility
of an ordinary twentieth-order Taylor polynomial, even from the right. -/
theorem first_hopping_charge_not_twenty {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A : Ω → ℝ} {N D : ℝ → ℝ → ℝ} {s K : ℝ} (h : UV.SeamResummed.FirstHoppingChargeExpansion μ A N D s K) :
    let F := fun e => deriv (fun g => N e g / D e g) 0
    (¬ ∃ Q : ℝ[X], Tendsto (fun e => (F e-Q.eval e)/e^20) (𝓝[>] 0) (𝓝 0)) ∧
      ¬ ContDiffAt ℝ 20 F 0 := no_twenty_of_charge_expansion h.2.1 h.2.2

open private UV.NeutralTipCharge.scaled_tail_bound from UV.NeutralTipChargeTaylor

/-- A tenth-power tail bound supplies every strictly subcritical positive
real moment, including the half-integer moment needed for signed charge. -/
theorem fractional_moment_of_tenth_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A : Ω → ℝ} (hA : Measurable A) (hp : ∀ x,0≤A x) {D : ℝ}
    (tail : Tendsto (fun t : ℝ => t^10*μ.real {x | t<A x}) atTop (𝓝 D))
    {b : ℝ} (hb : 0<b) (hb10 : b<10) : Integrable (fun x => (A x)^b) μ := by
  let T (t : ℝ) := μ.real {x | t<A x}
  let F (t : ℝ) := t^(b-1)*T t
  have mt : Measurable (fun t : ℝ => μ {ω | t<A ω}) :=
    Antitone.measurable (fun _ _ h => measure_mono fun _ hk => lt_of_le_of_lt h hk)
  have mF : Measurable F := (measurable_id.pow_const _).mul mt.ennreal_toReal
  obtain ⟨B,hB,cap⟩ := UV.NeutralTipCharge.scaled_tail_bound T (fun _ => measureReal_le_one) tail
  have soft : IntegrableOn F (Ioc 0 1) := by
    apply (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (by linarith : -1<b-1)).1.mono' mF.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    have nn := Real.rpow_nonneg ht.1.le (b-1)
    rw [Real.norm_of_nonneg (show 0≤F t from mul_nonneg nn ENNReal.toReal_nonneg)]
    exact mul_le_of_le_one_right nn measureReal_le_one
  have hard : IntegrableOn F (Ioi 1) := by
    apply ((integrableOn_Ioi_rpow_of_lt (by linarith : b-11 < -1) zero_lt_one).const_mul B).mono'
      mF.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have ht0 : (0:ℝ)<t := zero_lt_one.trans ht
    rw [Real.norm_of_nonneg (show 0≤F t from mul_nonneg (Real.rpow_nonneg ht0.le _) ENNReal.toReal_nonneg)]
    calc F t = (t^10*T t)*t^(b-11) := by
           dsimp [F]; rw [show b-1 = (10:ℝ)+(b-11) by ring, Real.rpow_add ht0]
           norm_num
           ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (cap t ht0.le) (Real.rpow_nonneg ht0.le _)
  have hi : IntegrableOn F (Ioi 0) := (Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ)≤1)) ▸
    (integrableOn_union.mpr ⟨soft,hard⟩)
  have eq := lintegral_comp_eq_lintegral_meas_lt_mul (f := A) (g := fun t : ℝ => t^(b-1)) μ
    (Eventually.of_forall hp) hA.aemeasurable (fun t _ => intervalIntegral.intervalIntegrable_rpow' (by linarith))
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => Real.rpow_nonneg (mem_Ioi.mp ht).le _)
  have scaled : Integrable (fun x => (A x)^b/b) μ := by
    refine ⟨((hA.pow_const b).div_const b).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all μ (fun x => div_nonneg (Real.rpow_nonneg (hp x) _) hb.le))).mpr ?_⟩
    have eval (x : Ω) : (∫ t in (0:ℝ)..A x, t^(b-1)) = A x^b/b := by
      rw [integral_rpow (Or.inl (by linarith)),sub_add_cancel,Real.zero_rpow hb.ne',sub_zero]
    simp_rw [eval] at eq
    rw [eq]
    have nn : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] F := (ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
      mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp ht).le _) ENNReal.toReal_nonneg
    apply lt_of_eq_of_lt _ ((hasFiniteIntegral_iff_ofReal nn).mp hi.hasFiniteIntegral)
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp [F,T]
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (mem_Ioi.mp ht).le _)]
    simp [measureReal_def,mul_comm]
  simpa only [div_mul_cancel₀ _ hb.ne'] using scaled.mul_const b

private def unitGaussian (y : ℝ) := exp (-(y^2/2))

private theorem unitGaussian_smooth (n : ℕ) : ContDiff ℝ n unitGaussian := by unfold unitGaussian; fun_prop

private theorem gaussian_monomial_cap (n : ℕ) :
    ∃ B : ℝ, 0≤B ∧ ∀ x : ℝ, |x|^n*unitGaussian x ≤ B := by
  let C := (2:ℝ)^n * n.factorial
  refine ⟨1+C,by dsimp [C]; positivity,?_⟩
  intro x
  have hx : 0≤x^2/2 := by positivity
  have hf := Real.pow_div_factorial_le_exp (x^2/2) hx n
  have fp : 0<(n.factorial:ℝ) := by positivity
  have hs : |x|^(2*n)*unitGaussian x ≤ C := by
    change |x|^(2*n)*exp (-(x^2/2)) ≤ _
    rw [Real.exp_neg,← div_eq_mul_inv]
    apply (div_le_iff₀ (exp_pos _)).mpr
    have hpow := (div_le_iff₀ fp).mp hf
    rw [div_pow] at hpow
    have h := (div_le_iff₀ (pow_pos (by norm_num : (0:ℝ)<2) n)).mp hpow
    rw [pow_mul,sq_abs]
    simpa only [C,mul_assoc,mul_left_comm,mul_comm] using h
  have gg : unitGaussian x≤1 := exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  have hpow : |x|^n ≤ 1+|x|^(2*n) := by
    rw [mul_comm 2 n,pow_mul]; nlinarith [sq_nonneg (|x|^n-1),sq_nonneg (|x|^n)]
  apply (mul_le_mul_of_nonneg_right hpow (exp_pos (-(x^2/2))).le).trans
  rw [add_mul,one_mul]; exact add_le_add gg hs

private theorem gaussian_polynomial_cap (P : ℤ[X]) :
    ∃ B : ℝ, 0≤B ∧ ∀ x : ℝ, |aeval x P| *unitGaussian x ≤ B := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨B,hB,bnd⟩ := hp
    obtain ⟨C,hC,cnd⟩ := hq
    exact ⟨B+C,add_nonneg hB hC,fun x => by
      rw [map_add]
      apply (mul_le_mul_of_nonneg_right (abs_add_le ..) (exp_pos _).le).trans
      rw [add_mul]; exact add_le_add (bnd x) (cnd x)⟩
  | monomial n a =>
    obtain ⟨B,hB,bnd⟩ := gaussian_monomial_cap n
    refine ⟨|(a:ℝ)| *B,mul_nonneg (abs_nonneg _) hB,?_⟩
    intro x
    simp only [←C_mul_X_pow_eq_monomial, map_mul,aeval_C,aeval_X, map_pow,abs_mul,abs_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (bnd x) (abs_nonneg _)

private theorem gaussian_profile_cap (n : ℕ) :
    ∃ B : ℝ, 0≤B ∧ ∀ x, ‖iteratedDeriv n unitGaussian x‖ ≤ B := by
  obtain ⟨B,hB,h⟩ := gaussian_polynomial_cap (hermite n)
  refine ⟨B,hB,fun x => ?_⟩
  unfold unitGaussian
  rw [iteratedDeriv_eq_iterate,Polynomial.deriv_gaussian_eq_hermite_mul_gaussian,
    Real.norm_eq_abs,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_pos (exp_pos _)]
  exact h x

/-- Differentiation in the signed real charge costs a half power of the
nonnegative path cost per derivative. A finite nineteenth half-moment
therefore yields global C¹⁹ regularity. -/
theorem signed_charge_contDiff_nineteen {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A : Ω → ℝ} (hA : Measurable A) (hp : ∀ ω,0≤A ω)
    (moment : Integrable (fun ω => A ω^(19/2 : ℝ)) μ) :
    ContDiff ℝ 19 (fun e : ℝ => ∫ ω, exp (-(e^2*A ω)) ∂μ) := by
  let t := fun ω => sqrt (2*A ω)
  have ht (ω) : 0≤t ω := sqrt_nonneg _
  have ht2 (ω) : (t ω)^2=2*A ω := sq_sqrt (mul_nonneg (by norm_num) (hp _))
  have hm : Measurable t := Real.continuous_sqrt.measurable.comp (hA.const_mul 2)
  have mom (n : ℕ) (hn : n≤19) : Integrable (fun ω => t ω^n) μ := by
    have h19 (ω) : t ω^19=(2:ℝ)^(19/2 : ℝ)*A ω^(19/2 : ℝ) := by
      rw [←Real.mul_rpow (by norm_num : 0≤(2:ℝ)) (hp ω), ←ht2 ω,←Real.rpow_natCast_mul (ht ω)]
      norm_num
    have big : Integrable (fun ω => 1+(t ω)^19) μ := by
      simp_rw [h19]
      exact (integrable_const 1).add (moment.const_mul _)
    apply big.mono' (hm.pow_const _).aestronglyMeasurable
    refine ae_of_all _ (fun ω => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (ht ω) _)]
    rcases le_total (t ω) 1 with h|h
    · linarith only [pow_le_one₀ (ht ω) h (n := n),pow_nonneg (ht ω) 19]
    · linarith only [pow_le_pow_right₀ h hn]
  let f := fun (n : ℕ) (e : ℝ) ω => (t ω)^n * iteratedDeriv n unitGaussian (t ω*e)
  let F := fun n e => ∫ ω,f n e ω ∂μ
  have smooth (n : ℕ) := (unitGaussian_smooth n).continuous_iteratedDeriv' n
  have mf (n : ℕ) (e : ℝ) : Measurable (f n e) :=
    (hm.pow_const n).mul ((smooth n).measurable.comp (hm.mul_const e))
  choose B hB cap using gaussian_profile_cap
  have cost (n e ω) : ‖f n e ω‖≤B n*t ω^n := by
    rw [show ‖f n e ω‖ = (t ω)^n*‖iteratedDeriv n unitGaussian (t ω*e)‖ by
      simp only [f,norm_mul,Real.norm_of_nonneg (pow_nonneg (ht ω) _)]]
    rw [mul_comm (B n)]
    exact mul_le_mul_of_nonneg_left (cap _ _) (pow_nonneg (ht _) _)
  have hi (n : ℕ) (hn : n≤19) (e : ℝ) : Integrable (f n e) μ :=
    ((mom n hn).const_mul (B n)).mono' (mf n e).aestronglyMeasurable (ae_of_all _ (cost n e))
  have cc (n : ℕ) (hn : n≤19) : Continuous (F n) := by
    apply continuous_iff_continuousAt.mpr
    intro e
    apply tendsto_integral_filter_of_dominated_convergence (fun ω => B n*t ω^n)
      (Eventually.of_forall (fun x => (mf n x).aestronglyMeasurable))
      (Eventually.of_forall (fun x => ae_of_all _ (cost n x))) ((mom n hn).const_mul (B n))
    exact ae_of_all _ (fun ω => (continuous_const.mul ((smooth n).comp (continuous_const.mul continuous_id))).continuousAt)
  have deriv_step (n : ℕ) (hn : n<19) (e : ℝ) : HasDerivAt (F n) (F (n+1) e) e := by
    apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (by norm_num : (0:ℝ)<1)
      (Eventually.of_forall (fun x => (mf n x).aestronglyMeasurable)) (hi n hn.le e)
      (F' := f (n+1)) (mf (n+1) e).aestronglyMeasurable (ae_of_all _ fun ω x _ => cost (n+1) x ω)
      ((mom (n+1) hn).const_mul _) ?_).2
    refine ae_of_all _ (fun ω x _ => ?_)
    have h := (((unitGaussian_smooth (n+1)).differentiable_iteratedDeriv' n).differentiableAt
      (x := t ω*x)).hasDerivAt
    convert ((h.comp x ((hasDerivAt_id x).const_mul (t ω))).const_mul ((t ω)^n)) using 1
    simp only [f,iteratedDeriv_succ,pow_succ,mul_one]; ring
  have reg (n : ℕ) : ∀ k : ℕ, n+k≤19 → ContDiff ℝ n (F k) := by
    induction n with
    | zero => intro k hk; exact contDiff_zero.mpr (cc k (by omega))
    | succ n ih =>
      intro k hk
      have hh := deriv_step k (by omega)
      rw [Nat.cast_succ]
      apply contDiff_succ_iff_deriv.mpr
      refine ⟨fun x => (hh x).differentiableAt,by simp,?_⟩
      rw [show deriv (F k) = F (k+1) from funext fun x => (hh x).deriv]
      exact ih (k+1) (by omega)
  convert reg 19 0 (by norm_num) using 1
  funext e
  apply integral_congr_ae
  refine ae_of_all _ (fun ω => ?_)
  simp only [f,iteratedDeriv_zero,pow_zero,one_mul,unitGaussian]
  congr 1
  rw [mul_pow,ht2]
  ring

/-- The tenth-power tail itself suffices for ordinary signed-charge C¹⁹. -/
theorem signed_charge_regular_from_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A : Ω → ℝ} (hA : Measurable A) (hp : ∀ x,0≤A x) {D : ℝ}
    (tail : Tendsto (fun t : ℝ => t^10*μ.real {x | t<A x}) atTop (𝓝 D)) :
    ContDiff ℝ 19 (fun e : ℝ => ∫ ω, exp (-(e^2*A ω)) ∂μ) :=
  signed_charge_contDiff_nineteen μ hA hp (fractional_moment_of_tenth_tail μ hA hp tail
    (by norm_num) (by norm_num))

/-- Sharp signed-charge threshold. A positive limiting tail coefficient
gives a C¹⁹ Laplace amplitude but excludes a twentieth-order Peano
polynomial at zero even on the positive half-line. -/
theorem signed_charge_sharp_regularity {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A : Ω → ℝ} (hA : Measurable A) (hp : ∀ x,0≤A x) {D : ℝ} (hD : 0<D)
    (tail : Tendsto (fun t : ℝ => t^10*μ.real {x | t<A x}) atTop (𝓝 D)) :
    let L := fun e : ℝ => ∫ ω,exp (-(e^2*A ω)) ∂μ
    ContDiff ℝ 19 L ∧ (¬ ∃ Q : ℝ[X], Tendsto (fun e => (L e-Q.eval e)/e^20) (𝓝[>] 0) (𝓝 0)) ∧
      ¬ ContDiffAt ℝ 20 L 0 := by
  intro L
  refine ⟨signed_charge_regular_from_tail μ hA hp tail,?_⟩
  have esq : Tendsto (fun e : ℝ => e^2) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).pow 2
    · filter_upwards [self_mem_nhdsWithin] with e he using sq_pos_of_pos (mem_Ioi.mp he)
  apply no_twenty_of_charge_expansion (K := D/(Nat.factorial 9 : ℝ)) (s := 1) (A := A) (μ := μ)
  · simpa only [one_mul] using positive_tail_twentieth_order μ hA hp hD tail
  · have loglim := (charge_log_coefficient μ hA hp tail).comp esq
    change Tendsto (fun e : ℝ => (L e-chargeMomentPolynomial μ A (e^2))/((e^2)^10*log (1/e^2))) _ _ at loglim
    simpa only [one_mul,←pow_mul,show 2*10=20 by decide] using loglim

/-- Sharp regularity for the normalized hopping derivative with no
duplication of the radial preparation and quotient hypotheses. -/
theorem first_hopping_charge_sharp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Ω → ℝ} {N D : ℝ → ℝ → ℝ} {s K : ℝ} (h : UV.SeamResummed.FirstHoppingChargeExpansion μ A N D s K)
    (hA : Measurable A) (hp : ∀ x,0≤A x) (moment : Integrable (fun ω => A ω^(19/2 : ℝ)) μ) :
    let F := fun e => deriv (fun g => N e g / D e g) 0
    ContDiff ℝ 19 F ∧ (¬ ∃ Q : ℝ[X], Tendsto (fun e => (F e-Q.eval e)/e^20) (𝓝[>] 0) (𝓝 0)) ∧
      ¬ ContDiffAt ℝ 20 F 0 := by
  intro F
  refine ⟨?_,first_hopping_charge_not_twenty h⟩
  rw [show F = _ from funext h.1]
  exact contDiff_const.mul (signed_charge_contDiff_nineteen μ hA hp moment)

private theorem polynomial_primitive (q : ℝ[X]) : ∃ P : ℝ[X], derivative P = q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨p',rfl⟩ := hp
    obtain ⟨q',rfl⟩ := hq
    exact ⟨p'+q',derivative_add ..⟩
  | monomial n a =>
    refine ⟨monomial (n+1) (a/(n+1:ℝ)),?_⟩
    rw [derivative_monomial_succ]
    congr 1
    field_simp

/-- One additional ordinary derivative at the origin already supplies
a one-sided Peano expansion. It need not be continuous in a neighborhood. -/
private theorem peano_of_last_derivative (n : ℕ) {f : ℝ → ℝ} (h : ContDiff ℝ n f)
    (hd : DifferentiableAt ℝ (iteratedDeriv n f) 0) :
    ∃ P : ℝ[X], Tendsto (fun x => (f x - P.eval x)/x^(n+1)) (𝓝[>] 0) (𝓝 0) := by
  induction n generalizing f with
  | zero =>
    have diff : DifferentiableAt ℝ f 0 := by simpa using hd
    refine ⟨C (f 0) + X*C (deriv f 0),?_⟩
    have H := (hasDerivAt_iff_isLittleO_nhds_zero.mp diff.hasDerivAt).mono
      (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))
    have H' := (Asymptotics.isLittleO_iff_tendsto' (by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact fun hh => False.elim ((mem_Ioi.mp hx).ne' hh))).mp H
    apply H'.congr
    intro x
    simp only [eval_add,eval_mul,eval_C,eval_X,zero_add,pow_one,smul_eq_mul]
    ring
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv] at h
    rw [iteratedDeriv_succ'] at hd
    obtain ⟨Q,approx⟩ := ih h.2.2 hd
    obtain ⟨R,hR⟩ := polynomial_primitive Q
    let P := R + C (f 0 - R.eval 0)
    refine ⟨P,?_⟩
    have de (x : ℝ) : HasDerivAt (fun y => f y - P.eval y) (deriv f x-Q.eval x) x := by
      have derP : derivative P=Q := by simp [P,hR]
      simpa only [derP] using ((h.1 x).hasDerivAt.sub (P.hasDerivAt x))
    have hz := tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))
    apply HasDerivAt.lhopital_zero_right_on_Ioo (by norm_num : (0:ℝ)<1)
      (fun x _ => de x) (g' := fun x => (n+2:ℝ)*x^(n+1))
    · intro x _
      convert (hasDerivAt_pow (n+2) x) using 1
      norm_num
    · intro x hx
      exact mul_ne_zero (by positivity) (pow_ne_zero _ hx.1.ne')
    · have lim := (h.1.continuous.sub P.continuous).continuousAt.tendsto.comp hz
      simpa [P] using lim
    · simpa using hz.pow (n+2)
    · have step := approx.div_const (n+2 : ℝ)
      rw [zero_div] at step
      exact step.congr (fun x => by rw [div_div,mul_comm (x^(n+1))])

/-- The ordinary derivative of order twenty fails to exist at zero:
the nineteenth derivative itself is not differentiable there. -/
theorem signed_charge_no_twentieth_derivative {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A : Ω → ℝ} (hA : Measurable A) (hp : ∀ x,0≤A x) {D : ℝ} (hD : 0<D)
    (tail : Tendsto (fun t : ℝ => t^10*μ.real {x | t<A x}) atTop (𝓝 D)) :
    let L := fun e : ℝ => ∫ ω, exp (-(e^2*A ω)) ∂μ
    ¬ DifferentiableAt ℝ (iteratedDeriv 19 L) 0 := by
  intro L hd
  have H := signed_charge_sharp_regularity μ hA hp hD tail
  exact H.2.1 (peano_of_last_derivative 19 H.1 hd)

theorem first_hopping_no_twentieth_derivative {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A : Ω → ℝ} {N D : ℝ → ℝ → ℝ} {s K : ℝ}
    (h : UV.SeamResummed.FirstHoppingChargeExpansion μ A N D s K)
    (hA : Measurable A) (hp : ∀ x,0≤A x) (moment : Integrable (fun ω => A ω^(19/2 : ℝ)) μ) :
    let F := fun e => deriv (fun g => N e g / D e g) 0
    ¬ DifferentiableAt ℝ (iteratedDeriv 19 F) 0 := by
  intro F hd
  have H := first_hopping_charge_sharp h hA hp moment
  exact H.2.1 (peano_of_last_derivative 19 H.1 hd)

end UV.NeutralTipCharge
