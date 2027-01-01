import UV.EditionAngularTrace

/-! Full transverse response at large axial geo-momentum. The spin
holonomy is bounded and independent of frequency. The extra summand
allows bounded circulation marks with the stated fixed-path decay. -/
noncomputable section
namespace UV.AngularWilson
open MeasureTheory Set Real Filter
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {T : Ω → ℝ}

def response (T : Ω → ℝ) (x v : Ω → ℝ → ℝ) (H : Ω → ℂ)
    (extra : Ω → ℝ → ℂ) (X : ℝ) (w : Ω) :=
  H w * mark (T w) (x w) (v w) (√X) * mark (T w) (x w) (v w) (-√X) + extra w X

theorem superconvergence (x v : Ω → ℝ → ℝ) (H : Ω → ℂ) (extra : Ω → ℝ → ℂ)
    (hi : Integrable (fun w => T w ^ 2) ρ) (hh : ℝ)
    (hp : ∀ᵐ w ∂ρ, 0 ≤ T w ∧ (∀ t ∈ Ioo 0 (T w), |v w t| ≤ 1) ∧ ‖H w‖ ≤ hh)
    (hd : ∀ᵐ w ∂ρ, Tendsto (mark (T w) (x w) (v w)) (cocompact ℝ) (𝓝 0))
    (he : ∀ᵐ w ∂ρ, Tendsto (extra w) atTop (𝓝 0) ∧
      ∀ X : ℝ, 0<X → ‖extra w X‖ ≤ hh * T w ^ 2)
    (hm : ∀ X : ℝ, 0<X → AEStronglyMeasurable (response T x v H extra X) ρ) :
    let F := fun X : ℝ => (∫ w, response T x v H extra X w ∂ρ) / (X:ℂ)
    Tendsto (fun X : ℝ => (X:ℂ)*F X) atTop (𝓝 0) := by
  intro F
  have hs : Tendsto Real.sqrt atTop atTop := by
    simpa only [←sqrt_eq_rpow] using tendsto_rpow_atTop (by norm_num : 0 < (1/2:ℝ))
  have hlim : ∀ᵐ w ∂ρ, Tendsto (fun X => response T x v H extra X w) atTop (𝓝 0) := by
    filter_upwards [hd,he] with w hw hwe
    have h₁ := (hw.mono_left atTop_le_cocompact).comp hs
    have h₂ := (hw.mono_left atBot_le_cocompact).comp (tendsto_neg_atTop_atBot.comp hs)
    simpa only [mul_zero,zero_add,response,Function.comp_def] using
      (((h₁.const_mul (H w)).mul h₂).add hwe.1)
  have hb : ∀ᶠ X in atTop, ∀ᵐ w ∂ρ, ‖response T x v H extra X w‖ ≤ (2*hh) * T w ^ 2 := by
    filter_upwards [eventually_gt_atTop 0] with X hX
    filter_upwards [hp,he] with w hw hwe
    refine (norm_add_le ..).trans ?_
    rw [norm_mul,norm_mul]
    have h := mark_bound (x:=x w) hw.1 hw.2.1
    have hn := (norm_nonneg _).trans hw.2.2
    have ht := hw.1
    exact (add_le_add (mul_le_mul (mul_le_mul hw.2.2 (h _) (norm_nonneg _) hn) (h _)
      (norm_nonneg _) (mul_nonneg hn ht)) (hwe.2 X hX)).trans_eq (by ring)
  have h := tendsto_integral_filter_of_dominated_convergence (μ:=ρ)
    (F:=response T x v H extra) (f:=fun _ => (0:ℂ)) (fun w => (2*hh) * T w ^ 2)
    ((eventually_gt_atTop 0).mono hm) hb (hi.const_mul _) hlim
  rw [integral_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with X hX
  dsimp only [F]
  rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hX.ne')]

end UV.AngularWilson
