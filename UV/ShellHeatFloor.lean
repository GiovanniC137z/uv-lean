import UV.ShellHeatTests

noncomputable section
namespace UV.ShellHeat
open MeasureTheory Set Metric Filter Real
open scoped Topology RealInnerProductSpace

variable {n : ℕ} {T δ : ℝ} (K : Neumann n) {x y : V n}

def base (z : V n) := exp (-(1/4)*‖z‖^2)
def massG (n : ℕ) := (π/(1/4))^(N n)

theorem base_integral (n : ℕ) : (∫ z : V n, base z) = massG n := by
  simpa [base,massG,N,V] using GaussianFourier.integral_rexp_neg_mul_sq_norm (V:=V n) (by norm_num : (0:ℝ)<1/4)

theorem base_int (n : ℕ) : Integrable (base (n:=n)) := by
  by_contra h
  have := base_integral n
  rw [integral_undef h] at this
  exact (by unfold massG; positivity : 0 < massG n).ne this

theorem gaussian_rescale (hδ : 0 < δ) (f : V n → ℝ) (y : V n) :
    (∫ z, f z * G n (δ^2) (‖z-y‖^2)) =
      ∫ w, f (y+δ • w) * base w := by
  let g (z : V n) := f z * G n (δ^2) (‖z-y‖^2)
  have h := Measure.integral_comp_smul_of_nonneg volume (fun z => g (y+z)) δ (hR:=hδ.le)
  rw [integral_add_left_eq_self,finrank_euclideanSpace_fin,smul_eq_mul] at h
  have he : (fun z => g (y+δ • z)) = fun z => (δ^n)⁻¹ * (f (y+δ • z)*base z) := by
    funext z
    have hp : (δ^2)^(-N n) = (δ^n)⁻¹ := by
      rw [Real.rpow_neg (by positivity),← Real.rpow_natCast δ 2,← Real.rpow_mul hδ.le,
        show (↑(2:ℕ):ℝ)*N n = n by unfold N; push_cast; ring,Real.rpow_natCast]
    unfold g G base
    rw [hp,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hδ.le,
      show -(δ*‖z‖)^2/(4*δ^2) = -(1/4)*‖z‖^2 by field_simp]
    ring
  rw [he,integral_const_mul] at h
  exact (mul_left_cancel₀ (by positivity : (δ^n)⁻¹ ≠ 0) h).symm

theorem Neumann.free_lower (hx : x ∈ B n) (hy : y ∈ B n) (ht : 0 < T) :
    G n T (‖x-y‖^2) ≤ K.p T x y * massG n := by
  have hc : Continuous (K.p T x) := (K.spatial ht).comp (continuous_const.prodMk continuous_id)
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:V n) 1).exists_bound_of_continuousOn hc.continuousOn
  have hn := (norm_nonneg _).trans (hM y hy)
  let f (z : V n) := min M (K.p T x z)
  have hf : Continuous f := continuous_const.min hc
  have hp (z) : 0 ≤ f z := le_min hn (K.pos T ht x z)
  have he (z) (hz : z ∈ B n) : f z = K.p T x z :=
    min_eq_right ((le_abs_self _).trans (hM z hz))
  let b (δ : ℝ) (w : V n) := f (y+δ • w) * base w
  have hb (δ) : ∀ᵐ w, ‖b δ w‖ ≤ M * base w := by
    filter_upwards with w
    have hw : 0 < base w := exp_pos _
    unfold b
    rw [norm_mul,Real.norm_of_nonneg (hp _),Real.norm_of_nonneg hw.le]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) hw.le
  have H : Continuous (fun δ => ∫ w, b δ w) := by
    exact continuous_of_dominated (F:=b) (fun _ => by unfold b base; fun_prop) hb
      ((base_int n).const_mul M) (ae_of_all _ (fun _ => by unfold b; fun_prop))
  have bound (δ : ℝ) (hδ : 0 < δ) :
      G n (T+δ^2) (‖x-y‖^2) ≤ ∫ w, b δ w := by
    refine (K.blur hx hy ht (sq_pos_of_pos hδ)).trans ?_
    have hi : Integrable (fun z => f z * G n (δ^2) (‖z-y‖^2)) := by
      have ig : Integrable (fun z : V n => G n (δ^2) (‖z-y‖^2)) := by
        by_contra bad
        have hz := gaussian_rescale hδ (fun _ => 1) y
        simp only [one_mul,integral_undef bad, base_integral] at hz
        exact (by unfold massG; positivity : 0 < massG n).ne hz
      apply (ig.const_mul M).mono' (by unfold G; fun_prop)
      filter_upwards with z
      have hz : 0 ≤ G n (δ^2) (‖z-y‖^2) := by unfold G; positivity
      rw [norm_mul,Real.norm_of_nonneg (hp _),Real.norm_of_nonneg hz]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) hz
    unfold b
    rw [← gaussian_rescale hδ f y]
    refine le_trans (le_of_eq (integral_congr_ae ?_)) (integral_mono_measure
      (Measure.restrict_le_self (s:=B n) (μ:=volume)) (ae_of_all _ fun z =>
        mul_nonneg (hp _) (by unfold G; positivity)) hi)
    filter_upwards [aeB n] with z hz
    rw [he z hz]
  have hL : ContinuousAt (fun δ : ℝ => G n (T+δ^2) (‖x-y‖^2)) 0 := by
    unfold G
    fun_prop (disch:=positivity)
  have lim := le_of_tendsto_of_tendsto hL.continuousWithinAt.tendsto
    (H.continuousAt.continuousWithinAt.tendsto (s:=Ioi 0)) (eventually_mem_nhdsWithin.mono bound)
  simpa [b,integral_const_mul,he y hy,base_integral] using lim

end UV.ShellHeat
