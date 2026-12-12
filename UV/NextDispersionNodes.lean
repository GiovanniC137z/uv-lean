import UV.DispersionNodes

/-! Finite-band dispersion bounds on absolute radial shell costs.
The polynomial is local in the transverse scalar F. The Hessian is X F(X). -/
noncomputable section
open MeasureTheory Finset Polynomial Filter
open scoped Topology ENNReal
namespace UV.DispersionNodes

variable {N : ℕ}

def sample (i : Fin (N + 1)) : ℝ := (i.val : ℝ) + 1

theorem sample_bounds (i : Fin (N+1)) : 1 ≤ sample i ∧ sample i ≤ (N:ℝ)+1 :=
  ⟨le_add_of_nonneg_left (Nat.cast_nonneg _),
   add_le_add_right (by exact_mod_cast (Nat.le_of_lt_succ i.isLt)) _⟩

theorem sample_pos (i : Fin (N+1)) : 0 < sample i :=
  zero_lt_one.trans_le (sample_bounds i).1

theorem dd_scale (y : Fin (N+1) → ℝ) (R : ℝ) (F : ℝ → ℝ) :
    dd (fun i => R * y i) F = (R⁻¹)^N * ∑ i, weight y i * F (R * y i) := by
  unfold dd weight Lagrange.nodalWeight
  simp only [← mul_sub, mul_inv, Finset.prod_mul_distrib, prod_const,
    card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.add_sub_cancel,
    Finset.mul_sum, mul_assoc]

/-- The common scale factors in the determinant and in the interpolation weights
cancel exactly. A single positive band gives the same positive constant at every
sufficiently large scale, without a tail mass assumption. -/
theorem sample_lower (y : Fin (N+1) → ℝ) (hy : ∀ i, 0 < y i)
    {F : ℝ → ℝ} {b M : ℝ} (hb : 0 ≤ b) (hm : 0 < M)
    (h : ∀ R : ℝ, 0 < R →
      M / (∏ i, (b+R*y i)) ≤ (-1:ℝ)^N * dd (fun i => R*y i) F) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℝ, 0 < R → b ≤ R → c / R ≤ ∑ i, |F (R*y i)| := by
  let D := ∏ i, (1 + y i)
  let W := 1 + ∑ i, |weight y i|
  have hd : 0 < D := Finset.prod_pos fun i _ => by linarith [hy i]
  have hw : 0 < W := add_pos_of_pos_of_nonneg zero_lt_one
    (sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨M / D / W, by positivity, fun R hr hbr => ?_⟩
  have hp : 0 < ∏ i, (b+R*y i) := prod_pos fun i _ =>
    add_pos_of_nonneg_of_pos hb (mul_pos hr (hy i))
  have hp' : ∏ i, (b+R*y i) ≤ R^(N+1) * D := by
    have h1 : ∏ i, (b+R*y i) ≤ ∏ i, (R*(1+y i)) :=
      prod_le_prod (fun i _ => add_nonneg hb (mul_pos hr (hy i)).le)
        (fun i _ => by linarith)
    simpa only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,D] using h1
  have h1 := (div_le_div_of_nonneg_left hm.le hp hp').trans (h R hr)
  rw [dd_scale] at h1
  have h2 := h1.trans (le_abs_self _)
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_mul,
    abs_of_pos (by positivity : 0 < (R⁻¹)^N)] at h2
  have h3 : |∑ i, weight y i * F (R*y i)| ≤ W * ∑ i, |F (R*y i)| := by
    rw [Finset.mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact (single_le_sum (f:=fun j => |weight y j|) (fun _ _ => abs_nonneg _)
      (mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  have h4 := h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  rw [pow_succ,inv_pow] at h4
  field_simp at h4 ⊢
  nlinarith [h4]

/-- Each dilated subinterval lies inside the same positive shell. Its
Jacobian in the integration variable is at most one. -/
private theorem scaled_interval {g : ℝ → ℝ} (hg : ∀ x, 0 ≤ g x) {Y v t : ℝ}
    (hY : 0 < Y) (ht : 1 ≤ t) (htv : t*(2*Y) ≤ v)
    (hi : IntegrableOn g (Set.Icc Y v)) :
    (∫ r in Set.Icc Y (2*Y), g (t*r)) ≤ ∫ x in Set.Icc Y v, g x := by
  have ht' := zero_lt_one.trans_le ht
  have h := intervalIntegral.integral_comp_mul_left (a:=Y) (b:=2*Y) g ht'.ne'
  rw [intervalIntegral.integral_of_le (by linarith : Y ≤ 2*Y),
    intervalIntegral.integral_of_le (by nlinarith : t*Y ≤ t*(2*Y)),
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc, smul_eq_mul] at h
  rw [h]
  refine (mul_le_of_le_one_left (integral_nonneg hg) (inv_le_one_of_one_le₀ ht)).trans ?_
  exact setIntegral_mono_set hi (.of_forall hg)
    (.of_forall fun _ hx => ⟨(show Y ≤ t*Y by nlinarith).trans hx.1,hx.2.trans htv⟩)

/-- Integrated absolute Hessian bound for the actual sample nodes 1 through N+1.
No pointwise sign of F, or of the subtracted current, is assumed. -/
theorem absolute_shell {F : ℝ → ℝ} (hf : ContinuousOn F (Set.Ioi 0))
    {c Y : ℝ} (hY : 0 < Y)
    (hl : ∀ R ∈ Set.Icc Y (2*Y), c / R ≤ ∑ i : Fin (N+1), |F (R * sample i)|) :
    c / ((N:ℝ)+1) * Y ≤ ∫ x in Set.Icc Y (2*((N:ℝ)+1)*Y), |x * F x| := by
  let g := fun x => |x * F x|
  let v := 2*((N:ℝ)+1)*Y
  have hc : ContinuousOn g (Set.Ioi 0) := (continuousOn_id.mul hf).abs
  have hi : IntegrableOn g (Set.Icc Y v) :=
    (hc.mono (fun _ hx => hY.trans_le hx.1)).integrableOn_Icc
  have hgi (i : Fin (N+1)) (_ : i ∈ univ) :
      IntegrableOn (fun R => g (sample i*R)) (Set.Icc Y (2*Y)) := by
    apply ContinuousOn.integrableOn_Icc
    exact hc.comp (continuousOn_const.mul continuousOn_id) fun _ hx =>
      mul_pos (sample_pos _) (hY.trans_le hx.1)
  have hl' : (∫ _ in Set.Icc Y (2*Y), c) ≤
      ∫ R in Set.Icc Y (2*Y), ∑ i : Fin (N+1), g (sample i * R) := by
    refine setIntegral_mono_on (integrable_const _) (integrable_finset_sum _ hgi)
      measurableSet_Icc fun R hR => ?_
    have hr := hY.trans_le hR.1
    have h := (div_le_iff₀ hr).mp (hl R hR)
    rw [Finset.sum_mul] at h
    refine h.trans (sum_le_sum fun i _ => ?_)
    unfold g
    rw [mul_comm R, abs_mul, abs_of_pos (mul_pos (sample_pos i) hr), mul_comm]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hr.le (sample_bounds i).1)
      (abs_nonneg _)
  rw [setIntegral_const, Real.volume_real_Icc, max_eq_left (by linarith), smul_eq_mul,
    integral_finset_sum _ hgi] at hl'
  have hup := Finset.sum_le_card_nsmul univ
    (fun i : Fin (N+1) => ∫ R in Set.Icc Y (2*Y), g (sample i * R))
    (∫ x in Set.Icc Y v, g x) fun i _ =>
      scaled_interval (fun x => abs_nonneg _) hY (sample_bounds i).1
        (by unfold v; nlinarith [(sample_bounds i).2]) hi
  rw [card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hup
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm _ ((N:ℝ)+1)]
  exact (show c*Y = (2*Y-Y)*c by ring).le.trans (hl'.trans hup)

end UV.DispersionNodes
