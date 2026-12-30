import UV.WilsonCurvatureSlice

/-! Linear upper bound with the spherical cutoff. Each complete cube
shell costs at most 156/L, independently of the shell number. -/
noncomputable section
open Real Finset UV.SectorPlane
open scoped ENNReal
namespace UV.LinkCurvature

theorem cutoff_upper {L h R : ℝ} (hL : 0<L) (hh : h ∈ Set.Icc (1:ℝ) 2)
    (hR : 0≤R) (j : Fin 4) :
    cost L h R j ≤ ENNReal.ofReal (R*(156/L)) := by
  let B (n : ℕ) := if (n:ℝ)+1 ≤ R then ENNReal.ofReal (6/(L*((n:ℝ)+1)^2)) else 0
  refine (ordered_torus_radial_shell_bound _ (item_zero L h R j) B (slice_shell hL hh j)).trans ?_
  rw [tsum_eq_sum (s:=range ⌊R⌋₊) ?_]
  · calc
      _ ≤ ∑ _ ∈ range ⌊R⌋₊, ENNReal.ofReal (156/L) := by
        refine sum_le_sum fun n _ => ?_
        dsimp only [B]
        split
        · rw [← ENNReal.ofReal_mul (by positivity)]
          apply le_of_eq
          congr 1
          field_simp
          norm_num
        rw [mul_zero];exact zero_le _
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,card_range,← ENNReal.ofReal_natCast,
          ←ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Nat.floor_le hR) (by positivity))
  intro n hn
  have e : ¬ (n:ℝ)+1≤R := by
    intro h
    have h1 : n+1 ≤ ⌊R⌋₊ := Nat.le_floor (by simpa using h)
    exact hn (mem_range.mpr h1)
  simp [B,e]

end UV.LinkCurvature
