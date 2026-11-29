import UV.ContinueWilsonHardPhoton
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Two visits sample the same normal interval. The average of the full
conditional Gaussian covariance includes its Dirichlet fluctuation. -/

noncomputable section
open MeasureTheory Set Real
open UV.SectorPlane
namespace UV

/-- The pushforward of two independent uniform coordinates on one fixed
interval by absolute separation, before division by its squared length. -/
theorem wilson_interval_distance {L : ℝ} (hL : 0≤L) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ r in (0:ℝ)..L, ∫ s in (0:ℝ)..L, f |r-s|) = 2 * ∫ t in (0:ℝ)..L, (L-t)*f t := by
  let F := fun t => ∫ v in (0:ℝ)..t, f v
  have hF (r : ℝ) : HasDerivAt F (f r) r := intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable _ _) hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun r => (hF r).continuousAt
  have hrow (r : ℝ) (hr : r ∈ Icc 0 L) :
      (∫ s in (0:ℝ)..L, f |r-s|) = F r + F (L-r) := by
    have hc' : Continuous (fun s : ℝ => f |r-s|) := hf.comp (continuous_const.sub continuous_id).abs
    rw [←intervalIntegral.integral_add_adjacent_intervals (hc'.intervalIntegrable 0 r) (hc'.intervalIntegrable r L)]
    congr 1
    · calc
        _ = ∫ s in (0:ℝ)..r, f (r-s) := intervalIntegral.integral_congr fun s hs => by
          rw [uIcc_of_le hr.1] at hs
          rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]
        _ = _ := by simp only [intervalIntegral.integral_comp_sub_left,sub_self,sub_zero,F]
    · calc
        _ = ∫ s in r..L, f (s-r) := intervalIntegral.integral_congr fun s hs => by
          rw [uIcc_of_le hr.2] at hs
          rw [abs_of_nonpos (sub_nonpos.mpr hs.1),neg_sub]
        _ = _ := by simp only [intervalIntegral.integral_comp_sub_right,sub_self,F]
  have hder (r : ℝ) : HasDerivAt (fun t => (t-L)*F t) (F r - (L-r)*f r) r := by
    convert ((hasDerivAt_id r).sub_const L).mul (hF r) using 1
    dsimp
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := L) (fun r _ => hder r)
    ((hc.sub ((continuous_const.sub continuous_id).mul hf)).intervalIntegrable _ _)
  have h0 : F 0 = 0 := intervalIntegral.integral_same
  rw [intervalIntegral.integral_sub (f := F) (g := fun r => (L-r)*f r) (hc.intervalIntegrable _ _) (((continuous_const.sub continuous_id).mul hf).intervalIntegrable _ _),
    sub_self,zero_mul,h0,mul_zero,sub_zero,sub_eq_zero] at hFTC
  rw [intervalIntegral.integral_congr (fun r hr => hrow r (by simpa only [uIcc_of_le hL] using hr)),
    intervalIntegral.integral_add (f := F) (g := fun t => F (L-t)) (hc.intervalIntegrable _ _) ((hc.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_left,sub_self,sub_zero,hFTC,two_mul]

/-- The dimensionless scalar depth multiplier in the transverse visit covariance. -/
def wilsonVisitMultiplier (L z : ℝ) : ℝ :=
  L⁻¹^2 * (∫ r in (0:ℝ)..L, ∫ s in (0:ℝ)..L, exp (-z*|r-s|))

theorem wilson_visit_triangle {L : ℝ} (hL : 0<L) (z : ℝ) :
    wilsonVisitMultiplier L z = ∫ t in (0:ℝ)..L, exp (-z*t)*(2/L)*(1-t/L) := by
  rw [wilsonVisitMultiplier, wilson_interval_distance (f := fun t => exp (-z*t)) hL.le (continuous_const.mul continuous_id |>.rexp),
    ←mul_assoc,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp
  field_simp

theorem wilson_visit_closed_form {L z : ℝ} (hL : 0<L) (hz : 0<z) :
    wilsonVisitMultiplier L z = 2*(L*z-1+exp (-(L*z)))/(L*z)^2 := by
  let F := fun t : ℝ => exp (-z*t)*((t-L)/z+1/z^2)
  have hd (t : ℝ) : HasDerivAt F ((L-t)*exp (-z*t)) t := by
    have h₁ := ((hasDerivAt_id t).const_mul (-z)).exp
    have h₂ := (((hasDerivAt_id t).sub_const L).div_const z).add_const (1/z^2)
    convert h₁.mul h₂ using 1
    dsimp
    field_simp
    ring
  rw [wilsonVisitMultiplier, wilson_interval_distance (f := fun t => exp (-z*t)) hL.le (continuous_const.mul continuous_id |>.rexp),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (((continuous_const.sub continuous_id).mul (continuous_const.mul continuous_id |>.rexp)).intervalIntegrable _ _)]
  simp only [F,sub_self,zero_div,zero_add,mul_zero,exp_zero,one_mul,zero_sub]
  rw [show -z*L = -(L*z) by ring]
  field_simp
  ring

theorem wilson_visit_zero (L : ℝ) (hL : 0<L) : wilsonVisitMultiplier L 0 = 1 := by
  simp [wilsonVisitMultiplier]
  field_simp

/-- Harmonic mean and Dirichlet covariance for a real transverse
component with boundary variance 1/(2z). -/
def wilsonVisitGreen (z r s : ℝ) : ℝ :=
  exp (-z*r)*exp (-z*s)/(2*z) + (exp (-z*|r-s|)-exp (-z*(r+s)))/(2*z)

theorem wilson_visit_green (z r s : ℝ) : wilsonVisitGreen z r s = exp (-z*|r-s|)/(2*z) := by
  rw [wilsonVisitGreen,← Real.exp_add,← mul_add]
  ring

theorem wilson_visit_covariance (u v : UnitVector OSFourSpace) {L : ℝ} (hL : 0<L) (p : OSFourSpace) (hp : p ≠ 0) :
    let z := ‖p‖^2
    L⁻¹^2 * (∫ r in (0:ℝ)..L, ∫ s in (0:ℝ)..L, wilsonTransverseEntry u v p * wilsonVisitGreen z r s) =
      wilsonTransverseEntry u v p * (2*(L*z-1+exp (-(L*z)))/(L*z)^2)/(2*z) := by
  intro z
  have hz : 0<z := sq_pos_of_pos (norm_pos_iff.mpr hp)
  rw [←wilson_visit_closed_form hL hz]
  simp_rw [wilson_visit_green,div_eq_mul_inv,←mul_assoc,intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const_mul]
  unfold wilsonVisitMultiplier
  ring

end UV
