import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

noncomputable section
namespace UV.SpinOrbit
open Real

def potential (θ l spin : ℝ) :=
  let b := sin (θ/2)^2
  (l*(l+1) + 2*b*spin + 2*b^2) / sin θ^2

/-- Both spin-orbit branches on the open polar chart, including the
restriction that the negative branch starts at orbital number one. -/
theorem lowest_potentials {θ : ℝ} (hp : 0<θ) (ht : θ<π) :
    IsLeast {v : ℝ | ∃ l : ℕ, v = potential θ l l} (1/2 * tan (θ/2)^2) ∧
    IsLeast {v : ℝ | ∃ l : ℕ, 1≤l ∧ v = potential θ l (-(l+1))}
      (1/2 * cot (θ/2)^2) := by
  have hs := sin_pos_of_pos_of_lt_pi (show 0<θ/2 by linarith) (by linarith : θ/2<π)
  have hc := cos_pos_of_mem_Ioo (show θ/2 ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith,by linarith⟩)
  have h : sin θ = 2 * sin (θ/2) * cos (θ/2) := by
    simpa only [show 2*(θ/2)=θ by ring] using sin_two_mul (θ/2)
  have hi := sin_sq_add_cos_sq (θ/2)
  have e0 : potential θ 0 0 = 1/2 * tan (θ/2)^2 := by
    unfold potential
    rw [h,tan_eq_sin_div_cos]
    field_simp
    ring
  have e1 : potential θ 1 (-(1+1)) = 1/2 * cot (θ/2)^2 := by
    have e : 1*(1+1) + 2*sin (θ/2)^2 * (-(1+1)) + 2*(sin (θ/2)^2)^2 =
        2*(cos (θ/2)^2)^2 := by
      rw [show cos (θ/2)^2 = 1 - sin (θ/2)^2 by linarith]
      ring
    unfold potential
    dsimp only
    rw [e,h,cot_eq_cos_div_sin]
    field_simp
  rw [←e0,←e1]
  refine ⟨⟨⟨0,by simp⟩,?_⟩,⟨⟨1,le_rfl,by simp⟩,?_⟩⟩
  · rintro _ ⟨l,rfl⟩
    unfold potential
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    simp only [zero_mul,mul_zero,add_zero,zero_add]
    exact le_add_of_nonneg_left (by positivity)
  · rintro _ ⟨l,hl,rfl⟩
    have h1 : 1≤(l:ℝ) := by exact_mod_cast hl
    unfold potential
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have h2 : 0 ≤ (l:ℝ) + 2 - 2*sin (θ/2)^2 := by nlinarith [sq_nonneg (cos (θ/2))]
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) h2]

end UV.SpinOrbit
