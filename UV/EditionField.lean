import UV.MagneticRatePlaneJointLimit

/-! The normalized magnetic remainder before the joint limit. The
trace norm uses the infimum over all nuclear decomposition budgets.
The bound does not require the state to commute with the heat. -/

noncomputable section
namespace UV.HorizontalField.Cartesian

open UV.ContinueNormalHolonomy UV.QuarticTrace UV.ThermalPair.Duhamel

def traceBudgets (ρ : NOp) : Set ℝ := {C | ∃ J : Type, NuclearCost J ρ C}

theorem traceBudgets_lower (ρ : NOp) : 0 ∈ lowerBounds (traceBudgets ρ) := by
  rintro C ⟨J,x,y,_,h,_⟩
  exact le_trans (tsum_nonneg fun j => mul_nonneg (norm_nonneg _) (norm_nonneg _)) h

/-- The constant works simultaneously for every root, nonzero field,
positive time and trace-class preparation. -/
theorem prepared_normalized_error (d : RadialRate) :
    ∃ K : ℝ, 0 < K ∧ ∀ (ρ : NOp), (traceBudgets ρ).Nonempty →
      ∀ (x b t : ℝ), b ≠ 0 → 0 < t →
      ‖(b ^ 2)⁻¹ • tr (ρ * root d x b t) -
        scalarMagneticQuadratic • tr (ρ * normalModeHeat t)‖ ≤
        K * sInf (traceBudgets ρ) * (b*t)^2 := by
  obtain ⟨K,hK,h⟩ := normalized_error d
  refine ⟨K,hK,?_⟩
  intro ρ hρ x b t hb ht
  have hpos : 0 < (b*t)^2*K := mul_pos (sq_pos_of_ne_zero (mul_ne_zero hb ht.ne')) hK
  rw [show K * sInf (traceBudgets ρ) * (b*t)^2 =
    sInf (traceBudgets ρ) * ((b*t)^2*K) by ring, ← div_le_iff₀ hpos]
  refine le_csInf hρ ?_
  rintro C ⟨J,c⟩
  rw [div_le_iff₀ hpos]
  let D := (b ^ 2)⁻¹ • root d x b t - scalarMagneticQuadratic • normalModeHeat t
  have bound : ‖pairOp c D‖ ≤ C * ‖D‖ := by
    have a : ‖pairOp c D‖ ≤ ‖(1 : NOp)‖*C*‖D‖ := (state_cost c D).trace_le
    have hc : 0 ≤ C := traceBudgets_lower ρ (show C ∈ traceBudgets ρ from ⟨J,c⟩)
    refine a.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := _)) hc
  have hc : 0 ≤ C := traceBudgets_lower ρ (show C ∈ traceBudgets ρ from ⟨J,c⟩)
  have r := bound.trans (mul_le_mul_of_nonneg_left (h x b t hb ht) hc)
  simp only [D,map_sub,(pairOp c).map_smul_of_tower] at r
  exact r

end UV.HorizontalField.Cartesian
