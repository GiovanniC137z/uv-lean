import UV.WilsonCurvatureSlice

/-! A positive cube inside the spherical cutoff gives a matching
linear lower bound. The constants are uniform for 1 ≤ h ≤ 2. -/
noncomputable section
open Real Finset UV.SectorPlane
open scoped ENNReal
namespace UV.LinkCurvature
open private UV.positiveCube UV.positiveCube_card UV.cube_energy from UV.ContinueWilsonVisitSharpSlice

def slope (L : ℝ) := exp (-2)/(2*(1+3*L))

theorem cube_item {L h R : ℝ} (hL : 0<L) (hh : 1≤h) {n : ℕ} (hn : 1 ≤ (n:ℝ))
    (hr : 2*(n:ℝ)≤R) (j : Fin 4) (k : OrderedHopWinding) (hk : k ∈ UV.positiveCube n) :
    ENNReal.ofReal (slope L / (n:ℝ)^2) ≤ item L h R j k := by
  obtain ⟨hk0,hk1⟩ := UV.cube_energy hk
  have hz : ‖wilsonSliceMomentum k‖ ≤ R := by
    refine le_trans ((sq_le_sq₀ (norm_nonneg _) (by positivity : (0:ℝ) ≤ 2*(n:ℝ))).mp ?_) hr
    linarith only [hk1,sq_nonneg (n:ℝ)]
  rw [item_eq hL h j hk0 hz]
  apply ENNReal.ofReal_le_ofReal
  let z := ‖wilsonSliceMomentum k‖^2
  have hm := (wilson_visit_reciprocal_bounds hL (sq_nonneg ‖wilsonSliceMomentum k‖)).1
  have hp := zero_lt_one.trans_le hn
  have hq : 0≤wilsonVisitMultiplier L z := le_trans (by positivity) hm
  calc
    slope L / (n:ℝ)^2 ≤ exp (-2)/(1+L*z)/2 := by
      rw [slope,div_div,div_div]
      have h0 : 0≤z := sq_nonneg _
      apply div_le_div_of_nonneg_left (exp_pos _).le (by positivity)
      have h1 : z ≤ 3*(n:ℝ)^2 := hk1
      nlinarith only [mul_le_mul_of_nonneg_left h1 hL.le,one_le_pow₀ hn (n:=2)]
    _ ≤ _ := div_le_div_of_nonneg_right (hm.trans (le_mul_of_one_le_left hq (one_le_pow₀ hh))) (by norm_num)

theorem cutoff_lower {L h R : ℝ} (hL : 0<L) (hh : 1≤h) (hR : 4≤R) (j : Fin 4) :
    ENNReal.ofReal (R*(slope L/4)) ≤ cost L h R j := by
  let n := ⌊R/2⌋₊
  have hr : 2*(n:ℝ) ≤ R := by linarith [show (n:ℝ) ≤ R/2 from Nat.floor_le (by linarith)]
  have hc : R/4 ≤ (n:ℝ) := by linarith [show R/2 < (n:ℝ)+1 from Nat.lt_floor_add_one _]
  have hn : 1 ≤ (n:ℝ) := by linarith
  have hp := zero_lt_one.trans_le hn
  have h0 : 0≤slope L := by unfold slope;positivity
  calc
    _ ≤ ENNReal.ofReal ((n:ℝ)*slope L) := ENNReal.ofReal_le_ofReal
      (by linarith only [mul_le_mul_of_nonneg_right hc h0])
    _ = ∑ _ ∈ UV.positiveCube n, ENNReal.ofReal (slope L / (n:ℝ)^2) := by
      rw [sum_const,nsmul_eq_mul,UV.positiveCube_card,←ENNReal.ofReal_natCast,
        ←ENNReal.ofReal_mul (by positivity)]
      congr 1
      push_cast
      field_simp
    _ ≤ _ := (sum_le_sum (cube_item hL hh hn hr j)).trans (ENNReal.sum_le_tsum _)

end UV.LinkCurvature
