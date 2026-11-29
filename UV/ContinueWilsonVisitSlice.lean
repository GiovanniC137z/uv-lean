import UV.ContinueWilsonVisitBounds
import UV.ContinueOrderedTorusShell

/-! The positive three-dimensional transverse slice of the visited photon.
The common depth also admits the ordinary pole at the zero-length atom. -/

noncomputable section
open Real Finset
open scoped ENNReal
open UV.SectorPlane
namespace UV

def wilsonSliceMomentum (k : OrderedHopWinding) : Spatial :=
  orderedTorusMomentum (fun _ => 1) k

/-- At zero length the boundary covariance carries residue one half. -/
def wilsonVisitFactor (L z : ℝ) : ℝ := if L = 0 then 1 else wilsonVisitMultiplier L z

def wilsonSliceWeight (L : ℝ) (k : OrderedHopWinding) : ℝ≥0∞ :=
  if k = 0 then 0 else ENNReal.ofReal (wilsonVisitFactor L (‖wilsonSliceMomentum k‖^2) /
    (2*‖wilsonSliceMomentum k‖^2))

def wilsonSliceBudget (L : ℝ) : ℝ≥0∞ := ∑' k, wilsonSliceWeight L k

theorem wilson_visit_factor_bounds {L z : ℝ} (hL : 0≤L) (hz : 0≤z) :
    exp (-2)/(1+L*z) ≤ wilsonVisitFactor L z ∧ wilsonVisitFactor L z ≤ 3/(1+L*z) := by
  rcases hL.eq_or_lt with h|h
  · subst L
    simp only [wilsonVisitFactor,if_true,zero_mul,add_zero,div_one]
    exact ⟨exp_le_one_iff.mpr (by norm_num),by norm_num⟩
  · simpa only [wilsonVisitFactor,if_neg h.ne'] using wilson_visit_reciprocal_bounds h hz

theorem wilson_shell_reciprocal_sum {a : ℝ} (ha : 0<a) :
    (∑' n : ℕ, ENNReal.ofReal (1/(1+(a*((n:ℝ)+1))^2))) ≤ ENNReal.ofReal (2/a) := by
  let u := fun n : ℕ => (1+a*n)⁻¹
  have hpos (n : ℕ) : 0 < 1+a*n := by positivity
  have hrow (n : ℕ) : 1/(1+(a*((n:ℝ)+1))^2) ≤ (2/a)*(u n-u (n+1)) := by
    have h₁ := hpos n
    have h₂ := hpos (n+1)
    push_cast at h₂
    have h₃ : 0 < 1+(a*((n:ℝ)+1))^2 := by positivity
    dsimp [u]
    push_cast
    rw [show (2/a)*((1+a*n)⁻¹-(1+a*((n:ℝ)+1))⁻¹) =
       2/((1+a*n)*(1+a*((n:ℝ)+1))) by field_simp; ring]
    apply (div_le_div_iff₀ h₃ (mul_pos h₁ h₂)).mpr
    have ht := sq_nonneg (a*((n:ℝ)+1)-1)
    have hd := mul_nonneg ha.le h₂.le
    nlinarith
  apply ENNReal.tsum_le_of_sum_range_le
  intro N
  rw [←ENNReal.ofReal_sum_of_nonneg (fun n _ => by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∑ n ∈ range N, (2/a)*(u n-u (n+1)) := sum_le_sum (fun n _ => hrow n)
    _ = (2/a)*(u 0-u N) := by rw [←mul_sum, sum_range_sub']
    _ ≤ 2/a := by
      have hz : u 0 = 1 := by simp [u]
      rw [hz]
      exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (inv_nonneg.mpr (hpos N).le))

theorem wilson_slice_upper {L : ℝ} (hL : 0<L) :
    wilsonSliceBudget L ≤ ENNReal.ofReal (78/√L) := by
  let j := fun n : ℕ => (n:ℝ)+1
  let B := fun n => ENNReal.ofReal (3 / ((2*(j n)^2)*(1+L*(j n)^2)))
  have hj (n : ℕ) : 0 < j n := by dsimp [j]; positivity
  have h := ordered_torus_radial_shell_bound (wilsonSliceWeight L) (by simp [wilsonSliceWeight]) B (by
    intro n k hk
    by_cases hzero : k=0
    · simp [wilsonSliceWeight,hzero]
    rw [wilsonSliceWeight,if_neg hzero]
    apply ENNReal.ofReal_le_ofReal
    let z := ‖wilsonSliceMomentum k‖^2
    have hzn : (j n)^2 ≤ z := pow_le_pow_left₀ (hj n).le hk _
    have hz : 0 < z := (sq_pos_of_pos (hj n)).trans_le hzn
    have hrow := (wilson_visit_factor_bounds hL.le hz.le).2
    change wilsonVisitFactor L z / (2*z) ≤ 3/((2*(j n)^2)*(1+L*(j n)^2))
    calc
      wilsonVisitFactor L z / (2*z) ≤ (3/(1+L*z))/(2*z) := div_le_div_of_nonneg_right hrow (by positivity)
      _ = 3/((2*z)*(1+L*z)) := by rw [div_div,mul_comm (1+L*z)]
      _ ≤ 3/((2*(j n)^2)*(1+L*(j n)^2)) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hzn (by norm_num)) (add_le_add_left (mul_le_mul_of_nonneg_left hzn hL.le) 1) (by positivity) (by positivity))
  apply h.trans
  calc
    _ = ENNReal.ofReal 39 * ∑' n : ℕ, ENNReal.ofReal (1/(1+(√L*((n:ℝ)+1))^2)) := by
      rw [←ENNReal.tsum_mul_left]
      apply tsum_congr
      intro n
      change ENNReal.ofReal (26*(j n)^2) * B n = ENNReal.ofReal 39 * _
      rw [show (√L*((n:ℝ)+1))^2 = L*(j n)^2 by rw [mul_pow, Real.sq_sqrt hL.le]]
      dsimp [B]
      rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by norm_num)]
      congr 1
      have hp := hj n
      field_simp
      ring
    _ ≤ ENNReal.ofReal 39 * ENNReal.ofReal (2/√L) := mul_le_mul_left' (wilson_shell_reciprocal_sum (sqrt_pos.mpr hL)) _
    _ = _ := by
      rw [←ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring

end UV
