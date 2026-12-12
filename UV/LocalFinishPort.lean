import UV.LocalFinishLimits

/-! The invariant vector in a sewn positive port and the common-shift mixture. -/
noncomputable section
namespace UV.LocalLaws
open MeasureTheory Set
open scoped ENNReal ComplexConjugate ComplexInnerProductSpace

theorem stationary_port {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →ₗ[ℂ] E) (e b : E) (he : ‖e‖=1) (ht : T e=e)
    (hs : ∀ x y, ⟪x,T y⟫=⟪T x,y⟫)
    (hp : ∀ x, 0≤⟪x,T x⟫.re) :
    let z := ⟪e,b⟫
    ⟪b,T b⟫ = (‖z‖^2:ℝ) + ⟪b-z • e,T (b-z • e)⟫ ∧
    ‖z‖^2 ≤ ⟪b,T b⟫.re := by
  intro z
  have h : ⟪b,T b⟫ = (‖z‖^2:ℝ) + ⟪b-z • e,T (b-z • e)⟫ := by
    have h1 : ⟪e,e⟫ = 1 := by rw [inner_self_eq_norm_sq_to_K,he]; norm_num
    have h2 : ⟪b,e⟫ = conj z := (inner_conj_symm _ _).symm
    rw [map_sub,map_smul,ht,inner_sub_left,inner_sub_right,inner_sub_right,
      inner_smul_right,inner_smul_left,inner_smul_left,inner_smul_right,h1,h2,hs e,ht]
    change _ = _ + (_ - _ - (conj z*z-_))
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]
    ring
  refine ⟨h,?_⟩
  rw [h,Complex.add_re,Complex.ofReal_re]
  exact le_add_of_nonneg_right (hp _)

theorem joint_ring {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (g : Ω → ℝ → ℂ) (hg : Measurable (Function.uncurry g)) (R : ℝ)
    (h : μ {ω | (∫⁻ x in Ioi R, ENNReal.ofReal (x*‖g ω x‖^2)) = ⊤} ≠ 0) :
    (∫⁻ ω,∫⁻ x in Ioi R, ENNReal.ofReal (x*‖g ω x‖^2) ∂volume ∂μ) = ⊤ := by
  apply lintegral_eq_top_of_measure_eq_top_ne_zero _ h
  have m : Measurable (fun p : Ω × ℝ => ENNReal.ofReal (p.2 * ‖g p.1 p.2‖^2)) :=
    (measurable_snd.mul (hg.norm.pow_const 2)).ennreal_ofReal
  exact (Measurable.lintegral_prod_right' m).aemeasurable

theorem deficit (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ → ℝ)
    (hi : Integrable c μ) (hp : ∀ᵐ x ∂μ,0<x) (hn : ∀ᵐ x ∂μ,0≤c x)
    {U : ℝ} (hU : ∀ x,U≤x → c x=0) :
    let cut := ∫ x, c 0-c x ∂μ
    c 0-cut = ∫ x in Ioo 0 U,c x ∂μ ∧
    (cut = c 0 ↔ ∀ᵐ x ∂μ.restrict (Ioo 0 U), c x=0) := by
  intro cut
  have h : c 0-cut = ∫ x in Ioo 0 U,c x ∂μ := by
    unfold cut
    rw [integral_sub (integrable_const _) hi,integral_const]
    simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul,sub_sub_cancel]
    rw [←integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    filter_upwards [hp] with x hx
    by_cases k : x<U
    · exact (indicator_of_mem (show x ∈ Ioo 0 U from ⟨hx,k⟩) c).symm
    rw [indicator_of_notMem (show x ∉ Ioo 0 U from fun t => k t.2),hU x (le_of_not_gt k)]
  refine ⟨h,?_⟩
  change cut = c 0 ↔ c =ᵐ[μ.restrict (Ioo 0 U)] 0
  rw [←integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae hn) hi.integrableOn,←h]
  exact ⟨fun e => by rw [e,sub_self],fun e => (sub_eq_zero.mp e).symm⟩


theorem small_event {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → ℝ) {p q : ℝ} (hpq : Real.HolderConjugate p q)
    (hw : 0 ≤ᵐ[μ] W) (hi : MemLp W (ENNReal.ofReal p) μ)
    (S : Set Ω) (hS : MeasurableSet S) :
    (∫ x in S, W x ∂μ) ≤ ((∫ x, W x ^ p ∂μ) ^ (1/p))*(μ.real S)^(1-1/p) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hpq hw
    (show 0 ≤ᵐ[μ] S.indicator (fun _ => (1:ℝ)) from
      .of_forall (fun x => indicator_nonneg (fun _ _ => zero_le_one) x))
    hi ((memLp_const _).indicator hS)
  have e (x : Ω) : W x*S.indicator (fun _ => (1:ℝ)) x=S.indicator W x := by
    by_cases hx : x∈S <;> simp [hx]
  have e' (x : Ω) : (S.indicator (fun _ => (1:ℝ)) x)^q =
      S.indicator (fun _ => (1:ℝ)) x := by
    have hq := hpq.symm.pos
    by_cases hx : x∈S <;> simp [hx,Real.zero_rpow hq.ne']
  simp_rw [e,e'] at h
  rw [integral_indicator hS,integral_indicator hS,setIntegral_const,smul_eq_mul,mul_one] at h
  rw [show 1-1/p=1/q by linarith [hpq.one_div_add_one_div]]
  exact h

theorem history_distance {E : Type*} [NormedAddCommGroup E]
    (A W : ℕ → E → E) (v u : ℕ → E) (h0 : u 0 = v 0)
    (hw : ∀ i x y, ‖W i x-W i y‖≤‖x-y‖)
    (ha : ∀ i x y, ‖A i x-A i y‖≤‖x-y‖)
    (hu : ∀ i, u (i+1) = A i (W i (u i))) (hv : ∀ i, v (i+1) = W i (v i)) (n : ℕ) :
    ‖u n-v n‖ ≤ ∑ i ∈ Finset.range n, ‖A i (v (i+1))-v (i+1)‖ := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [Finset.sum_range_succ,hu n]
    have h := dist_triangle (A n (W n (u n))) (A n (v (n+1))) (v (n+1))
    simp only [dist_eq_norm] at h
    refine le_trans h (add_le_add ?_ le_rfl)
    rw [hv n]
    exact (ha _ _ _).trans ((hw _ _ _).trans ih)

theorem heat_step (μ : Measure ℝ) [IsProbabilityMeasure μ] (hp : ∀ᵐ x ∂μ,0≤x)
    (hi : Integrable (fun x => x) μ)
    {t M : ℝ} (ht : 0≤t) (hm : (∫ x, x ∂μ) ≤ M) :
    Real.sqrt (∫ x, (1-Real.exp (-(t*x)))^2 ∂μ) ≤ Real.sqrt (t*M) := by
  have h : ∀ᵐ x ∂μ, (1-Real.exp (-(t*x)))^2 ≤ t*x := by
    filter_upwards [hp] with x hx
    have hp' : 0≤1-Real.exp (-(t*x)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
    have hq : 1-Real.exp (-(t*x)) ≤ 1 := sub_le_self _ (Real.exp_pos _).le
    nlinarith [Real.add_one_le_exp (-(t*x))]
  have ih : Integrable (fun x => (1-Real.exp (-(t*x)))^2) μ := by
    apply (hi.const_mul t).mono' (by fun_prop)
    filter_upwards [h] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hx
  apply Real.sqrt_le_sqrt
  refine (integral_mono_ae ih (hi.const_mul t) h).trans ?_
  rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hm ht

end UV.LocalLaws
