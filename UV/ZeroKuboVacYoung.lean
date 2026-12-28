import UV.ZeroKuboVacWeighted

/-! Time translation preserves Lebesgue measure on the line. Cauchy–Schwarz and Fubini give the needed L¹ to L² convolution estimate, including a proof of integrability. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

variable {F K f : ℝ → ℝ} {M : ℝ}

theorem Budget.shift (hf : Budget volume f M) (u : ℝ) :
    Budget volume (fun t => f (t+u)) M := by
  refine ⟨hf.1.comp_add_right u,?_⟩
  exact (integral_add_right_eq_self (fun s => f s^2) u).le.trans hf.2

theorem young (hk : Integrable K) (hm : Measurable K) (hf : Measurable f)
    (hs : Budget volume f M) (hF : Measurable F)
    (he : ∀ t,F t=∫ s,K s*f (t+s)) :
    Budget volume F ((∫ s,|K s|)^2*M) := by
  let W (t s : ℝ) := |K s| *f (t+s)^2
  have h (s) : (∫ t,W t s)=|K s| *(∫ t,f t^2) := by
    dsimp only [W]
    rw [integral_const_mul,integral_add_right_eq_self (fun s => f s^2)]
  have hw : Integrable (Function.uncurry W) (volume.prod volume) := by
    have hm' : Measurable (fun p : ℝ × ℝ => W p.1 p.2) :=
      (continuous_abs.measurable.comp (hm.comp measurable_snd)).mul
        ((hf.comp (measurable_fst.add measurable_snd)).pow_const 2)
    apply (integrable_prod_iff' hm'.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun s => (hs.shift s).1.const_mul |K s|,?_⟩
    have hh (t s) : ‖W t s‖=W t s :=
      Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))
    simp only [Function.uncurry_apply_pair,hh,h]
    exact hk.abs.mul_const _
  let A := ∫ s, |K s|
  have hj : ∀ᵐ t : ℝ, ‖F t ^ 2‖ ≤ A * ∫ s,W t s := by
    filter_upwards [hw.prod_right_ae] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg _),he]
    exact weighted (f:=fun s => f (t+s)) hk ht
  have hi := hw.integral_prod_left.const_mul A
  have ht := hi.mono' (hF.pow_const 2).aestronglyMeasurable hj
  refine ⟨ht,(integral_mono_ae ht hi ?_).trans ?_⟩
  · filter_upwards [hj] with t hv
    exact (le_abs_self _).trans hv
  simp only [Function.uncurry_apply_pair,integral_const_mul,integral_integral_swap hw,h,
    integral_mul_const,A]
  rw [←mul_assoc,←sq]
  exact mul_le_mul_of_nonneg_left hs.2 (sq_nonneg _)

end UV.SlabPhoton.Vacuum
