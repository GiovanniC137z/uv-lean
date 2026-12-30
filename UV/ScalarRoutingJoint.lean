import UV.ScalarRoutingParam
import UV.ScalarRoutingTail

/-! Absolute rearrangement of the whole scalar-bubble difference.
The mass in the unshifted leg may vanish. -/
noncomputable section
namespace UV.ScalarRouting
open Real MeasureTheory Set

theorem monotone_heat (a b c : ℝ) (h : b≤c) :
    heat a c ≤ᵐ[μ] heat a b := by
  rw [μ,μx,μt,Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioi)] with z hz
  have hx : z.1 ∈ Ioo (0:ℝ) 1 := hz.1
  have ht : 0<z.2 := hz.2
  have hh : mix a b z.1 ≤ mix a c z.1 :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hx.2.le))
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_right hh ht.le))) ht.le

def pair (a b : ℝ) (p q : Q) (z : ℝ × ℝ) :=
  heat (‖q‖^2+a) (‖q‖^2+b) z - heat (‖q‖^2+a) (‖q+p‖^2+b) z

theorem joint {a b : ℝ} (ha : 0≤a) (hb : 0<b) (p : Q) :
    Integrable (Function.uncurry (pair a b p)) (volume.prod μ) ∧
    (∫ q,delta a b p q) = ∫ z,(∫ q,pair a b p q z) ∂μ := by
  have h : ∀ᵐ q, Integrable (pair a b p q) μ ∧ (∫ z,pair a b p q z ∂μ) = delta a b p q ∧
      (∫ z,‖pair a b p q z‖ ∂μ) = ‖delta a b p q‖ := by
    have hzero : ∀ᵐ q : Q,q≠0 := by simp [ae_iff]
    filter_upwards [hzero] with q hq
    have hr := norm_pos_iff.mpr hq
    obtain ⟨hi,he⟩ := base (by positivity : 0<‖q‖^2+a) (by positivity : 0<‖q‖^2+b)
    obtain ⟨hj,hf⟩ := base (by positivity : 0<‖q‖^2+a) (by positivity : 0<‖q+p‖^2+b)
    have hδ : (∫ z,pair a b p q z ∂μ) = delta a b p q := by
      unfold pair delta
      rw [integral_sub hi hj,he,hf]
    refine ⟨hi.sub hj,hδ,?_⟩
    rw [←hδ]
    rcases le_total (‖q‖^2+b) (‖q+p‖^2+b) with hl|hl
    · have hs : 0 ≤ᵐ[μ] pair a b p q := (monotone_heat (‖q‖^2+a) _ _ hl).mono
        (fun _ h => sub_nonneg.mpr h)
      rw [Real.norm_of_nonneg (integral_nonneg_of_ae hs)]
      exact integral_congr_ae (hs.mono fun _ h => Real.norm_of_nonneg h)
    · have hs : pair a b p q ≤ᵐ[μ] 0 := (monotone_heat (‖q‖^2+a) _ _ hl).mono
        (fun _ h => sub_nonpos.mpr h)
      rw [Real.norm_of_nonpos (integral_nonpos_of_ae hs),← integral_neg]
      exact integral_congr_ae (hs.mono fun _ h => Real.norm_of_nonpos h)
  have hi : Integrable (Function.uncurry (pair a b p)) (volume.prod μ) := by
    apply (integrable_prod_iff (by apply Measurable.aestronglyMeasurable;unfold Function.uncurry pair heat mix;fun_prop)).mpr
    exact ⟨h.mono fun _ u => u.1,(tail ha hb p).norm.congr (h.mono fun _ u => u.2.2.symm)⟩
  exact ⟨hi,(integral_congr_ae (h.mono fun _ u => u.2.1.symm)).trans (integral_integral_swap hi)⟩

end UV.ScalarRouting
