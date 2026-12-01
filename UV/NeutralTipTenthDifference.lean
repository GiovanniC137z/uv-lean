import UV.NeutralTipDivergentMoment
import Mathlib.Algebra.Group.ForwardDiff

/-! A tenth-order finite-difference test of the response, using only values
at physical squared charges. It does not require any lower moment. -/
noncomputable section
namespace UV.NeutralTipCharge
open MeasureTheory Real Filter Set
open scoped Topology
open private arbitrarily_large_tenth_moment finite_truncated_moment from UV.NeutralTipDivergentMoment

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
variable {A : Ω → ℝ} (mA : Measurable A) (pos : ∀ ω, 0 ≤ A ω)
include mA pos

private theorem difference_integrable {h u : ℝ} (hh : 0 ≤ h) (hu : 0 ≤ u) (n : ℕ) :
    Integrable (fun ω => (exp (-(h*A ω))-1)^n * exp (-(u*A ω))) μ := by
  apply Integrable.of_bound (by fun_prop) 1
  apply ae_of_all
  intro ω
  have bd (t : ℝ) (ht : 0≤t) : exp (-(t*A ω)) ≤ 1 :=
    exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht (pos ω)))
  rw [norm_mul,norm_pow,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (bd _ hh)),
    abs_of_pos (exp_pos _)]
  apply mul_le_one₀ _ (exp_nonneg _) (bd _ hu)
  exact pow_le_one₀ (by linarith only [bd h hh]) (by linarith only [exp_nonneg (-(h*A ω))])

/-- The forward difference can be taken under the probability integral
at any nonnegative squared charge and step. -/
theorem laplace_forward_difference {h : ℝ} (hh : 0≤h) (n : ℕ) {u : ℝ} (hu : 0≤u) :
    (fwdDiff h)^[n] (fun t : ℝ => ∫ ω,exp (-(t*A ω)) ∂μ) u =
      ∫ ω,(exp (-(h*A ω))-1)^n * exp (-(u*A ω)) ∂μ := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',fwdDiff,ih (add_nonneg hu hh),ih hu,
      ←integral_sub (difference_integrable μ mA pos hh (add_nonneg hu hh) n)
        (difference_integrable μ mA pos hh hu n)]
    apply integral_congr_ae
    apply ae_of_all
    intro ω
    dsimp only
    rw [show -((u+h)*A ω)=-(u*A ω)+(-(h*A ω)) by ring,exp_add,pow_succ]
    ring

omit [IsFiniteMeasure μ] mA pos in
private theorem one_sub_exp_lower {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) :
    x / 2 ≤ 1 - exp (-x) := by
  have p : 0 < 1+x := by linarith
  have bound := (one_div_le_one_div_of_le p (by linarith only [Real.add_one_le_exp x] : 1+x ≤ exp x))
  rw [Real.exp_neg, ←one_div]
  have c : 1/(1+x) ≤ 1-x/2 := (div_le_iff₀ p).mpr (by nlinarith only [mul_nonneg hx (sub_nonneg.mpr h1)])
  linarith

/-- An infinite tenth moment forces divergence of the normalized tenth
forward difference, regardless of which lower moments exist. -/
theorem tenth_difference_of_infinite_moment (inf : ¬Integrable (fun ω => A ω^10) μ) :
    Tendsto (fun h : ℝ => (fwdDiff h)^[10] (fun u : ℝ => ∫ ω,exp (-(u*A ω)) ∂μ) 0 / h^10)
      (𝓝[>] 0) atTop := by
  apply tendsto_atTop.2
  intro b
  obtain ⟨N,hN⟩ := arbitrarily_large_tenth_moment μ mA pos inf (2^10*b)
  have n0 : 0<(N:ℝ)+1 := by positivity
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (inv_pos.mpr n0)).filter_mono (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))] with h hh hs
  have hp : 0<h := hh
  let S := {ω | A ω≤(N:ℝ)}
  have ms : MeasurableSet S := measurableSet_le mA measurable_const
  let D := fun ω => (exp (-(h*A ω))-1)^10 * exp (-((0:ℝ)*A ω))
  have comp (ω) : ((h/2)^10)*S.indicator (fun w => A w^10) ω ≤ D ω := by
    dsimp only [D]
    rw [zero_mul,neg_zero,exp_zero,mul_one,show (exp (-(h*A ω))-1)^10=(1-exp (-(h*A ω)))^10 by ring]
    by_cases cut : ω∈S
    · rw [indicator_of_mem cut,←mul_pow]
      apply pow_le_pow_left₀ (mul_nonneg (by positivity) (pos ω))
      have hi : h*A ω ≤ 1 := calc
        _ ≤ ((N:ℝ)+1)⁻¹*((N:ℝ)+1) := mul_le_mul hs.le
          ((show A ω≤(N:ℝ) from cut).trans (by linarith)) (pos _) (inv_nonneg.mpr n0.le)
        _ = 1 := inv_mul_cancel₀ n0.ne'
      linarith only [one_sub_exp_lower (mul_nonneg hp.le (pos ω)) hi]
    · rw [indicator_of_notMem cut,mul_zero]
      positivity
  have bound := integral_mono ((finite_truncated_moment μ mA pos 10 N).const_mul ((h/2)^10))
    (difference_integrable μ mA pos hp.le (le_refl 0) 10) comp
  rw [integral_const_mul,integral_indicator ms] at bound
  rw [laplace_forward_difference μ mA pos hp.le 10 (le_refl 0)]
  apply (le_div_iff₀ (pow_pos hp _)).mpr
  exact (calc
    b*h^10 = (h/2)^10*(2^10*b) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hN.le (by positivity)).trans bound

omit [IsFiniteMeasure μ] mA pos in
private theorem scaled_polynomial_difference (c : ℕ → ℝ) (h : ℝ) :
    (fwdDiff h)^[10] (fun t : ℝ => ∑ j ∈ Finset.range 11,c j*t^j) 0 =
      (Nat.factorial 10 : ℝ)*c 10*h^10 := by
  let P := fun (t : ℝ) => ∑ j ∈ Finset.range 11, (c j*h^j)*t^j
  have scale : (fwdDiff h)^[10] (fun t : ℝ => ∑ j ∈ Finset.range 11,c j*t^j) 0 =
      (fwdDiff (1:ℝ))^[10] P 0 := by
    simp only [fwdDiff_iter_eq_sum_shift,P,zero_add,nsmul_eq_mul,mul_one,mul_pow]
    congr 1
    ext k
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [scale]
  let term (j : ℕ) := (c j*h^j) • (fun t : ℝ => t^j)
  have pol : P=∑ j ∈ Finset.range 11,term j := by
    ext t
    simp [P,term,Finset.sum_apply,smul_eq_mul]
  rw [pol,fwdDiff_iter_finset_sum,Finset.sum_range_succ,Finset.sum_eq_zero (s:=Finset.range 10)
    (fun i hi => by
      simp [term,fwdDiff_iter_const_smul,fwdDiff_iter_pow_eq_zero_of_lt (R:=ℝ) (Finset.mem_range.mp hi)]),zero_add]
  simp [term,fwdDiff_iter_const_smul,fwdDiff_iter_eq_factorial,smul_eq_mul]
  ring

/-- No polynomial in squared charge through degree ten can agree with the
response at zero and leave a remainder of order little-o of u^10 on the right. -/
theorem no_tenth_expansion_of_infinite_moment (inf : ¬Integrable (fun ω => A ω^10) μ) (c : ℕ→ℝ) :
    let L := fun u : ℝ => ∫ ω,exp (-(u*A ω)) ∂μ
    let P := fun u : ℝ => ∑ j ∈ Finset.range 11,c j*u^j
    L 0=P 0 → ¬Tendsto (fun u : ℝ => (L u-P u)/u^10) (𝓝[>] 0) (𝓝 0) := by
  intro L P hzero expansion
  let E := fun u : ℝ => L u-P u
  have err (k : ℕ) : Tendsto (fun h : ℝ => E ((k:ℝ)*h)/h^10) (𝓝[>] 0) (𝓝 0) := by
    cases k with
    | zero => simp [E,hzero]
    | succ k =>
      let a : ℝ := (k+1:ℕ)
      have ap : 0<a := by dsimp [a]; positivity
      have tends : Tendsto (fun h : ℝ => a*h) (𝓝[>] 0) (𝓝[>] 0) := by
        apply tendsto_nhdsWithin_iff.mpr
        refine ⟨?_,?_⟩
        · simpa using (tendsto_const_nhds (x:=a)).mul (tendsto_id.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0)))
        · filter_upwards [self_mem_nhdsWithin] with h (hh : 0<h) using mul_pos ap hh
      have t := (expansion.comp tends).const_mul (a^10)
      rw [mul_zero] at t
      apply t.congr'
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0<h)
      change a^10*((L (a*h)-P (a*h))/(a*h)^10)=E (a*h)/h^10
      rw [mul_pow]
      dsimp [E]
      field_simp [ap.ne',hh.ne']
  let w := fun k : ℕ => ((-1:ℤ)^(10-k)*(Nat.choose 10 k:ℤ))
  have difference : Tendsto (fun h : ℝ => (fwdDiff h)^[10] E 0/h^10) (𝓝[>] 0) (𝓝 0) := by
    have t (k : ℕ) := (err k).const_mul (w k:ℝ)
    simp only [mul_zero] at t
    have q := tendsto_finset_sum (Finset.range 11) (fun k _ => t k)
    simpa only [Finset.sum_const_zero] using q.congr (fun h => by
      rw [fwdDiff_iter_eq_sum_shift,Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k _
      simp [w,zsmul_eq_mul,nsmul_eq_mul,mul_div_assoc])
  have sum := difference.add (tendsto_const_nhds (x:=(Nat.factorial 10:ℝ)*c 10))
  rw [zero_add] at sum
  have finite : Tendsto (fun h : ℝ => (fwdDiff h)^[10] L 0 /h^10) (𝓝[>] 0)
      (𝓝 ((Nat.factorial 10:ℝ)*c 10)) := by
    apply sum.congr'
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0<h)
    have decomp : L = E+P := by ext u; simp [E]
    have hp := scaled_polynomial_difference c h
    change (fwdDiff h)^[10] P 0 = _ at hp
    rw [decomp,fwdDiff_iter_add,Pi.add_apply,hp,add_div]
    field_simp [hh.ne']
  exact not_tendsto_nhds_of_tendsto_atTop (tenth_difference_of_infinite_moment μ mA pos inf) _ finite


/-- For signed electric charge, the same obstruction rules out every
two-sided ordinary Taylor polynomial through degree twenty. -/
theorem no_twentieth_electric_expansion (inf : ¬Integrable (fun ω => A ω^10) μ) (c : ℕ→ℝ) :
    let L := fun u : ℝ => ∫ ω,exp (-(u*A ω)) ∂μ
    let P := fun e : ℝ => ∑ j ∈ Finset.range 21,c j*e^j
    L 0=P 0 → ¬Tendsto (fun e : ℝ => (L (e^2)-P e)/e^20) (𝓝[≠] 0) (𝓝 0) := by
  intro L P initial expansion
  let Q := fun u : ℝ => ∑ j ∈ Finset.range 11,c (2*j)*u^j
  have average (e : ℝ) : (P e+P (-e))/2=Q (e^2) := by
    dsimp [P,Q]
    norm_num [Finset.sum_range_succ]
    ring
  have atzero : L 0=Q 0 := by simpa [initial] using (average 0)
  apply no_tenth_expansion_of_infinite_moment μ mA pos inf (fun j => c (2*j)) atzero
  have root : Tendsto sqrt (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) := by
    simpa using continuous_sqrt.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0))
  have plus : Tendsto sqrt (𝓝[>] (0:ℝ)) (𝓝[≠] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨root,?_⟩
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0<h) using (sqrt_pos.mpr hh).ne'
  have minus : Tendsto (fun u : ℝ => -sqrt u) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using root.neg,?_⟩
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0<h) using neg_ne_zero.mpr (sqrt_pos.mpr hh).ne'
  have lim := ((expansion.comp plus).add (expansion.comp minus)).div_const 2
  simp only [add_zero,zero_div] at lim
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin] with u (hu : 0<u)
  change (((L ((sqrt u)^2)-P (sqrt u))/(sqrt u)^20+
    (L ((-sqrt u)^2)-P (-sqrt u))/(-sqrt u)^20)/2)=(L u-Q u)/u^10
  have power : (sqrt u)^20=u^10 := by rw [show (20:ℕ)=2*10 by decide,pow_mul,sq_sqrt hu.le]
  have eq := average (sqrt u)
  rw [sq_sqrt hu.le] at eq
  rw [sq_sqrt hu.le,neg_sq,sq_sqrt hu.le,show (-sqrt u)^20=(sqrt u)^20 by ring,power,←eq]
  ring


end UV.NeutralTipCharge
