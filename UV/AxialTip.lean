import UV.AxialMinimum

/-! Compactly supported continuations for the neutral mode. The cutoff is exactly linear on (R,2R). -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.HolonomyBoundary

open UV.RoughCurvature UV.ExpandedNormalWord UV.AbsoluteContinuity
variable {b r t a : ℝ} {v : ℝ → ℝ}

def tent (R z : ℝ) := max 0 (min 1 (2-z/R))

theorem tent_ac (R t : ℝ) : AbsolutelyContinuousOnInterval (tent R) 0 t := by
  have hl : LipschitzWith (⟨|R⁻¹|,abs_nonneg _⟩) (fun z : ℝ => 2-z/R) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq,NNReal.coe_mk]
    rw [show 2-x/R-(2-y/R)=(-R⁻¹)*(x-y) by ring,abs_mul,abs_neg]
  exact ((hl.const_min 1).const_max 0).lipschitzOnWith.absolutelyContinuousOnInterval

variable {R z : ℝ}

theorem tent_full (hR : 0<R) (hz : z≤R) : tent R z=1 := by
  have hh := (div_le_one hR).mpr hz
  rw [tent,min_eq_left (by linarith),max_eq_right zero_le_one]

theorem tent_empty (hR : 0<R) (hz : 2*R≤z) : tent R z=0 := by
  have hh := (le_div_iff₀ hR).mpr hz
  rw [tent,max_eq_left ((min_le_right _ _).trans (by linarith))]

theorem tent_mid (hR : 0<R) (hz : z∈Ioo R (2*R)) : tent R z=2-z/R := by
  have h₁ := (one_le_div hR).mpr hz.1.le
  have h₂ := (div_le_iff₀ hR).mpr hz.2.le
  rw [tent,min_eq_right (by linarith),max_eq_right (by linarith)]

theorem tent_deriv (hR : 0<R) (g : ℝ) :
    density 0 (fun z => g*tent R z) =ᵐ[volume]
      (Ioo R (2*R)).indicator (fun _ => g^2/R^2) := by
  have hr : ∀ᵐ z : ℝ, z≠R := by simp [ae_iff]
  have hs : ∀ᵐ z : ℝ, z≠2*R := by simp [ae_iff]
  filter_upwards [hr,hs] with z hz hz'
  rw [density,zero_pow (by decide : (2:ℕ)≠0),zero_mul,add_zero]
  by_cases h : z∈Ioo R (2*R)
  · have he : (fun x => g*tent R x) =ᶠ[𝓝 z] (fun x : ℝ => g*(2-x/R)) := by
      filter_upwards [isOpen_Ioo.mem_nhds h] with x hx
      rw [tent_mid hR hx]
    rw [indicator_of_mem h,he.deriv_eq,((((hasDerivAt_id' z).div_const R).const_sub 2).const_mul g).deriv]
    ring
  rw [indicator_of_notMem h]
  have h' : (fun x => g*tent R x) =ᶠ[𝓝 z] (fun _ => g*tent R z) := by
    by_cases h1 : z<R
    · filter_upwards [gt_mem_nhds h1] with x hx
      rw [tent_full hR (le_of_lt hx),tent_full hR h1.le]
    have h2 : 2*R<z := by
      by_contra! ha
      exact h ⟨lt_of_le_of_ne (not_lt.mp h1) hz.symm,lt_of_le_of_ne ha hz'⟩
    filter_upwards [lt_mem_nhds h2] with x hx
    rw [tent_empty hR (le_of_lt hx),tent_empty hR h2.le]
  rw [h'.deriv_eq,deriv_const']
  norm_num

end UV.HolonomyBoundary
