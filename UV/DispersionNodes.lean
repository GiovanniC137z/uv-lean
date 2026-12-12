import Mathlib.LinearAlgebra.Lagrange
import UV.RevisionGaussExchange

/-! Positive spectral tests after finitely many local subtractions.
The signed divided difference is defined by its actual interpolation
weights. The separate resolvents need not be integrable. -/
noncomputable section
open MeasureTheory Polynomial Lagrange Finset
namespace UV.DispersionNodes
variable {N : ℕ} (Y : Fin (N+1) → ℝ)

def weight (i : Fin (N+1)) := nodalWeight univ Y i
def dd (F : ℝ → ℝ) := ∑ i, weight Y i * F (Y i)

theorem polynomial (hi : Function.Injective Y) (p : ℝ[X]) (hp : p.degree < N) :
    dd Y p.eval = 0 := by
  have hv : Set.InjOn Y (univ : Finset (Fin (N+1))) := hi.injOn
  have hcard : #(univ : Finset (Fin (N+1))) = N+1 := by simp
  have hint := eq_interpolate (f:=p) hv (by rw [hcard]; exact hp.trans (by exact_mod_cast Nat.lt_succ_self N))
  have h := congrArg (fun q : ℝ[X] => q.coeff N) hint
  rw [interpolate_eq_nodalWeight_mul_nodal_div_X_sub_C] at h
  simp only [finset_sum_coeff,coeff_eq_zero_of_degree_lt hp] at h
  rw [h]
  exact Finset.sum_congr rfl fun i hi' => by
    have hn : (nodal (univ.erase i) Y).coeff N = 1 := by
      have eq : (nodal (univ.erase i) Y).natDegree = N := by simp [natDegree_nodal]
      simpa only [eq] using (show (nodal (univ.erase i) Y).coeff (nodal (univ.erase i) Y).natDegree = 1 from nodal_monic)
    rw [← nodal_erase_eq_nodal_div hi', coeff_mul_C,coeff_C_mul,hn,mul_one]
    rfl

theorem kernel (hi : Function.Injective Y) (hy : ∀ i, 0 < Y i)
    {s : ℝ} (hs : 0 ≤ s) :
    (-1:ℝ)^N * dd Y (fun x => (s+x)⁻¹) = (∏ i, (s+Y i))⁻¹ := by
  have hx : ∀ i ∈ (univ : Finset (Fin (N+1))), -s ≠ Y i := fun i _ => by linarith [hy i]
  have h := eval_interpolate_not_at_node 1 hx
  rw [interpolate_one hi.injOn univ_nonempty, eval_one, eval_nodal] at h
  simp only [Pi.one_apply,mul_one,show ∀ i, -s-Y i = -(s+Y i) from fun i => by ring,
    prod_neg,card_univ,Fintype.card_fin, inv_neg,mul_neg,sum_neg_distrib,pow_succ] at h
  refine eq_inv_of_mul_eq_one_left ?_
  unfold dd weight
  linear_combination -h

def subtracted (P : ℝ → ℝ[X]) (s x : ℝ) := (s+x)⁻¹ - (P s).eval x

theorem eliminate (hi : Function.Injective Y) (hy : ∀ i, 0 < Y i)
    (P : ℝ → ℝ[X]) {s : ℝ} (hs : 0 ≤ s) (hP : (P s).degree < N) :
    (-1:ℝ)^N * dd Y (subtracted P s) = (∏ i, (s+Y i))⁻¹ := by
  unfold subtracted dd
  simp only [mul_sub,sum_sub_distrib]
  rw [show (∑ i, weight Y i * (P s).eval (Y i)) = 0 from polynomial Y hi (P s) hP,mul_zero,sub_zero]
  exact kernel Y hi hy hs


theorem dispersion (hi : Function.Injective Y) (hy : ∀ i, 0 < Y i)
    (ρ : Measure ℝ) (hs : ∀ᵐ s ∂ρ, 0 ≤ s) (p : ℝ[X]) (hp : p.degree < N)
    (P : ℝ → ℝ[X]) (hP : ∀ᵐ s ∂ρ, (P s).degree < N)
    (hint : ∀ i, Integrable (fun s => subtracted P s (Y i)) ρ) :
    let F := fun x => p.eval x + ∫ s, subtracted P s x ∂ρ
    Integrable (fun s => (∏ i, (s+Y i))⁻¹) ρ ∧
      (-1:ℝ)^N * dd Y F = ∫ s, (∏ i, (s+Y i))⁻¹ ∂ρ := by
  intro F
  let f := fun i s => weight Y i * subtracted P s (Y i)
  have hf (i) (_ : i ∈ (univ : Finset (Fin (N+1)))) : Integrable (f i) ρ :=
    (hint i).const_mul _
  have hg : Integrable (fun s => (-1:ℝ)^N * ∑ i, f i s) ρ :=
    (integrable_finset_sum _ hf).const_mul _
  have he : (fun s => (-1:ℝ)^N * ∑ i, f i s) =ᵐ[ρ] fun s => (∏ i, (s+Y i))⁻¹ := by
    filter_upwards [hs,hP] with s h h'
    exact eliminate Y hi hy P h h'
  refine ⟨hg.congr he, ?_⟩
  rw [←integral_congr_ae he,integral_const_mul,integral_finset_sum _ hf]
  have hpol := polynomial Y hi p hp
  unfold dd at hpol
  simp only [dd,F,f,mul_add,sum_add_distrib,hpol,zero_add,integral_const_mul]

theorem lower (hy : ∀ i, 0 < Y i) (ρ : Measure ℝ) (hs : ∀ᵐ s ∂ρ, 0 ≤ s)
    (a : ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hi : Integrable (fun s => (∏ i, (s+Y i))⁻¹) ρ) :
    ρ.real (Set.Icc a b) / (∏ i, (b+Y i)) ≤ ∫ s, (∏ i, (s+Y i))⁻¹ ∂ρ := by
  have hp (s : ℝ) (h : 0 ≤ s) : 0 < ∏ i, (s+Y i) :=
    Finset.prod_pos (fun i _ => add_pos_of_nonneg_of_pos h (hy i))
  let k := (∏ i, (b+Y i))⁻¹
  have hm : ∀ᵐ s ∂ρ, ‖(Set.Icc a b).indicator (fun _ => k) s‖ ≤ (∏ i, (s+Y i))⁻¹ := by
    filter_upwards [hs] with s h
    by_cases h' : s ∈ Set.Icc a b
    · rw [Set.indicator_of_mem h', Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hp b hb))]
      exact inv_anti₀ (hp s h) (prod_le_prod
        (fun i _ => (add_pos_of_nonneg_of_pos h (hy i)).le)
        (fun _ _ => add_le_add_right h'.2 _))
    rw [Set.indicator_of_notMem h',norm_zero]
    exact (inv_pos.mpr (hp s h)).le
  have h := integral_mono_ae (hi.mono' (aestronglyMeasurable_const.indicator measurableSet_Icc) hm)
    hi (hm.mono fun _ h => (Real.le_norm_self _).trans h)
  rw [integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul] at h
  exact (div_eq_mul_inv _ _).le.trans h


/-- First N terms of the resolvent expansion at x₀, via the geometric recurrence. -/
def taylor (z s : ℝ) : ℕ → ℝ[X]
  | 0 => 0
  | n+1 => C (s+z)⁻¹ + C (s+z)⁻¹ * (C z-X) * taylor z s n

theorem taylor_degree (z s : ℝ) (n : ℕ) : (taylor z s n).degree < n := by
  induction n with
  | zero => simp [taylor]
  | succ n ih =>
    have a : (C (s+z)⁻¹ * (C z-X)).degree ≤ 1 := by
      refine (degree_mul_le _ _).trans ?_
      have h : (C z-X).degree ≤ 1 :=
        degree_sub_le _ _ |>.trans (max_le (degree_C_le.trans (by norm_num)) degree_X.le)
      simpa using add_le_add (degree_C_le (a:=(s+z)⁻¹)) h
    rw [taylor]
    refine degree_add_le _ _ |>.trans_lt (max_lt (degree_C_le.trans_lt (by exact_mod_cast Nat.succ_pos n)) ?_)
    refine (degree_mul_le _ _).trans_lt (lt_of_le_of_lt (add_le_add_right a _) ?_)
    rw [Nat.cast_succ, add_comm (n : WithBot ℕ)]
    exact WithBot.add_lt_add_left (by simp) ih

theorem remainder {x z s : ℝ} (hx : 0<x) (hz : 0<z) (hs : 0≤s) (n : ℕ) :
    subtracted (fun t => taylor z t n) s x = ((z-x)/(s+z))^n * (s+x)⁻¹ := by
  induction n with
  | zero => simp [taylor, subtracted]
  | succ n ih =>
    simp only [subtracted] at *
    rw [taylor, eval_add, eval_mul, eval_mul, eval_sub, eval_C, eval_C, eval_X, pow_succ,
      mul_right_comm _ ((z-x)/(s+z)), ←ih]
    field_simp
    ring

private theorem compare {s a : ℝ} (hs : 0 ≤ s) (ha : 0<a) :
    (s+a)⁻¹ ≤ (1+a⁻¹) * (1+s)⁻¹ := by
  field_simp
  nlinarith [sq_nonneg a]

theorem integrable {ρ : Measure ℝ} (hs : ∀ᵐ s ∂ρ, 0 ≤ s) {n : ℕ}
    (hm : Integrable (fun s => ((1+s)⁻¹)^(n+1)) ρ) {x z : ℝ} (hx : 0<x) (hz : 0<z) :
    Integrable (fun s => subtracted (fun t => taylor z t n) s x) ρ := by
  let K := (|z-x| *(1+z⁻¹))^n * (1+x⁻¹)
  have h : Integrable (fun s => ((z-x)/(s+z))^n * (s+x)⁻¹) ρ := by
    refine (hm.const_mul K).mono' (by exact (by fun_prop : Measurable
      (fun s : ℝ => ((z-x)/(s+z))^n * (s+x)⁻¹)).aestronglyMeasurable) ?_
    filter_upwards [hs] with s h
    rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_div,abs_of_pos (by positivity : 0<s+z),
      abs_of_pos (by positivity : 0<(s+x)⁻¹),div_eq_mul_inv]
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (compare h hz) (abs_nonneg (z-x))) n)
      (compare h hx) (by positivity) (by positivity)).trans_eq ?_
    unfold K
    simp only [pow_succ, mul_pow]
    ring
  exact h.congr (hs.mono fun s h => (remainder hx hz h n).symm)

theorem finite_subtractions (hi : Function.Injective Y) (hy : ∀ i, 0 < Y i)
    (ρ : Measure ℝ) (hs : ∀ᵐ s ∂ρ, 0 ≤ s)
    (hm : Integrable (fun s => ((1+s)⁻¹)^(N+1)) ρ) (p : ℝ[X]) (hp : p.degree < N)
    (a : ℝ) {z b : ℝ} (hz : 0<z) (hb : 0≤b) :
    let F := fun x => p.eval x + ∫ s, subtracted (fun t => taylor z t N) s x ∂ρ
    (-1:ℝ)^N * dd Y F = (∫ s, (∏ i, (s+Y i))⁻¹ ∂ρ) ∧
      ρ.real (Set.Icc a b) / (∏ i, (b+Y i)) ≤ (-1:ℝ)^N * dd Y F := by
  intro F
  obtain ⟨int,eq⟩ := dispersion Y hi hy ρ hs p hp (fun t => taylor z t N)
    (.of_forall fun s => taylor_degree z s N) (fun i => integrable hs hm (hy i) hz)
  exact ⟨eq,(lower Y hy ρ hs a hb int).trans_eq eq.symm⟩


open Filter
open scoped Topology

theorem common_zero_impossible (hy : ∀ i, 0 < Y i)
    {F : ℝ → ℝ} {b M : ℝ} (hb : 0 ≤ b) (hm : 0 < M)
    (h : M / (∏ i, (b+Y i)) ≤ (-1:ℝ)^N * dd Y F) :
    ¬ ∀ i, F (Y i) = 0 := by
  intro hf
  have p : 0 < ∏ i, (b+Y i) :=
    Finset.prod_pos (fun i _ => add_pos_of_nonneg_of_pos hb (hy i))
  have := (div_pos hm p).trans_le h
  simp [dd,hf] at this

/-- Scale the nodes together, leaving the subtraction point fixed.
A positive band prevents o(1/X) decay even if the full mass is infinite. -/
theorem excludes_superconvergence (hy : ∀ i, 0 < Y i) {F : ℝ → ℝ}
    {b M : ℝ} (hb : 0 ≤ b) (hm : 0 < M)
    (h : ∀ R : ℝ, 0 < R →
      M / (∏ i, (b+R*Y i)) ≤ (-1:ℝ)^N * dd (fun i => R*Y i) F) :
    ¬ Tendsto (fun X => X*F X) atTop (𝓝 0) := by
  intro hf
  let term := fun (R : ℝ) i =>
    (b+R*Y i)*F (R*Y i) * ∏ j ∈ univ.erase i, ((b/R+Y j)/(Y i-Y j))
  have lim (i) : Tendsto (fun R => term R i) atTop (𝓝 0) := by
    have hr : Tendsto (fun R => R*Y i) atTop atTop := tendsto_id.atTop_mul_const (hy i)
    have t := hf.comp hr
    have z : Tendsto (fun R => F (R*Y i)) atTop (𝓝 0) := by
      apply (t.div_atTop hr).congr'
      filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
      simp only [Function.comp_apply,mul_div_cancel_left₀ _ (ne_of_gt (mul_pos hR (hy i)))]
    have p := tendsto_finset_prod (univ.erase i) (fun j _ =>
      (((tendsto_const_nhds (x:=b)).div_atTop tendsto_id).add_const (Y j)).div_const (Y i-Y j))
    have v := ((z.const_mul b).add t).mul p
    simpa only [term,add_mul,Function.comp_apply,id_eq,mul_zero,zero_add,zero_mul] using v
  have v := (tendsto_finset_sum univ (fun i _ => lim i)).const_mul ((-1:ℝ)^N)
  simp only [sum_const_zero,mul_zero] at v
  apply hm.not_ge
  apply ge_of_tendsto v
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hr
  have hp : 0 < ∏ i, (b+R*Y i) :=
    Finset.prod_pos (fun i _ => add_pos_of_nonneg_of_pos hb (mul_pos hr (hy i)))
  refine ((div_le_iff₀ hp).1 (h R hr)).trans_eq ?_
  rw [mul_assoc,dd,Finset.sum_mul]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  unfold term weight nodalWeight
  rw [←Finset.mul_prod_erase univ (fun j => b+R*Y j) (mem_univ i)]
  have eq (j) : (b/R+Y j)/(Y i-Y j) = (R*Y i-R*Y j)⁻¹ * (b+R*Y j) := by
    rw [←mul_sub,mul_inv_rev,div_eq_mul_inv]
    rw [show b/R+Y j = R⁻¹*(b+R*Y j) by field_simp]
    ring
  simp_rw [eq]
  rw [Finset.prod_mul_distrib]
  ring


end UV.DispersionNodes
