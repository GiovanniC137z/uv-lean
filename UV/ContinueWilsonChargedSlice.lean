import UV.ContinueWilsonChargedLoops
import UV.ContinueWilsonVisitSlice

/-! A one-visit charged trace is borderline on the four-torus. With its
axial frequency fixed, all three perpendicular components can be summed. -/

noncomputable section
open Real Finset
open scoped ENNReal
open UV.SectorPlane
namespace UV

theorem wilson_charged_factor_slice (j : Fin 4) (m : ℤ) (k : OrderedHopWinding) :
    wilsonChargedFactor (j.insertNth m k) = 1/(1+(m:ℝ)^2+‖wilsonSliceMomentum k‖^2)^2 := by
  simp only [wilsonChargedFactor,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,
    wilsonSliceMomentum,orderedTorusMomentum,PiLp.toLp_apply,one_mul]
  rw [Fin.sum_univ_succAbove _ j]
  simp [add_assoc]

theorem wilson_charged_perpendicular_sum (j : Fin 4) (m : ℤ) :
    (∑' k : OrderedHopWinding, ENNReal.ofReal (wilsonChargedFactor (j.insertNth m k))) ≤
      ENNReal.ofReal (106/(1+|(m:ℝ)|)) := by
  classical
  let b := √(1 + (m:ℝ)^2)
  have hb : 0 < b := sqrt_pos.mpr (by positivity)
  have hb2 : b^2 = 1 + (m:ℝ)^2 := sq_sqrt (by positivity)
  have hb1 : 1 ≤ b := by nlinarith [sq_nonneg (m:ℝ)]
  have hmb : |(m:ℝ)| ≤ b := by nlinarith [sq_abs (m:ℝ),abs_nonneg (m:ℝ)]
  let w := fun k : OrderedHopWinding => ENNReal.ofReal (1/(b^2+‖wilsonSliceMomentum k‖^2)^2)
  let W := fun k : OrderedHopWinding => if k=0 then 0 else w k
  let x := fun n : ℕ => (n:ℝ)+1
  have hx (n : ℕ) : 0 < x n := by dsimp [x]; positivity
  have shell := ordered_torus_radial_shell_bound W (by simp [W])
    (fun n => ENNReal.ofReal (1/(b^2 + (x n)^2)^2)) (by
      intro n k hk
      by_cases hz : k=0
      · simp [W,hz]
      rw [show W k=w k by simp [W,hz]]
      apply ENNReal.ofReal_le_ofReal
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_left₀ (by positivity) (add_le_add_left (pow_le_pow_left₀ (hx n).le hk 2) _) _)
  have bound :
      (∑' k, W k) ≤ ENNReal.ofReal (26/b^2) * (∑' n : ℕ,
          ENNReal.ofReal (1/(1+(b⁻¹*((n:ℝ)+1))^2))) := by
    apply shell.trans
    rw [←ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro n
    rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    change 26*(x n)^2 * (1/(b^2+(x n)^2)^2) ≤ 26/b^2 * (1/(1+(b⁻¹*x n)^2))
    have hden : 0 < b^2+(x n)^2 := by positivity
    have he : 26/b^2 * (1/(1+(b⁻¹*x n)^2)) = 26/(b^2+(x n)^2) := by
      field_simp
    rw [he]
    field_simp
    nlinarith [sq_nonneg b]
  have hW : (∑' k, W k) ≤ ENNReal.ofReal (52/b) := calc
    _ ≤ _ := bound
    _ ≤ ENNReal.ofReal (26/b^2) * ENNReal.ofReal (2/b⁻¹) :=
      mul_le_mul_left' (wilson_shell_reciprocal_sum (inv_pos.mpr hb)) _
    _ = _ := by rw [←ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp; norm_num
  have zero : w 0 = ENNReal.ofReal (1/(b^2)^2) := by
    have hz : wilsonSliceMomentum 0 = 0 := by ext i; simp [wilsonSliceMomentum,orderedTorusMomentum]
    simp [w,hz]
  have decomp (k) : w k = (if k=0 then w 0 else 0) + W k := by
    by_cases hk : k=0 <;> simp [hk,W]
  simp_rw [wilson_charged_factor_slice,←hb2]
  change (∑' k,w k) ≤ _
  calc
    _ = w 0 + ∑' k,W k := by
      calc
        _ = ∑' k, ((if k=0 then w 0 else 0) + W k) := tsum_congr decomp
        _ = _ := by rw [ENNReal.tsum_add]; simp
    _ ≤ ENNReal.ofReal (1/b) + ENNReal.ofReal (52/b) := by
      rw [zero]
      apply add_le_add _ hW
      apply ENNReal.ofReal_le_ofReal
      apply one_div_le_one_div_of_le hb
      calc
        b ≤ b^2 := by nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hb1)]
        _ ≤ (b^2)^2 := by
          have : 1≤b^2 := by nlinarith [sq_nonneg (m:ℝ)]
          nlinarith [mul_nonneg (sq_nonneg b) (sub_nonneg.mpr this)]
    _ ≤ _ := by
      rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [←add_div]
      apply (div_le_div_iff₀ hb (by positivity)).mpr
      linarith

end UV
