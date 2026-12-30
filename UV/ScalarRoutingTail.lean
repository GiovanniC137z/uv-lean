import UV.SchwingerParameterIntegral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! A common absolute majorant for the massless–massive and
massive–massive differences in the Euclidean center loop. -/
noncomputable section
namespace UV.ScalarRouting
open Real MeasureTheory Set

abbrev Q := EuclideanSpace ℝ (Fin 4)

def delta (a b : ℝ) (p q : Q) :=
  1/((‖q‖^2+a)*(‖q‖^2+b)) - 1/((‖q‖^2+a)*(‖q+p‖^2+b))

theorem radial : Integrable (fun q : Q => 1/(‖q‖^2*(‖q‖+1)^3)) := by
  rw [integrable_fun_norm_addHaar (E:=Q) volume (f:=fun r:ℝ => 1/(r^2*(r+1)^3))]
  refine (shifted_rpow_Ioi_integrable (show (1:ℝ)<2 by norm_num)
    (show (0:ℝ)<1 by norm_num)).mono' (by apply Measurable.aestronglyMeasurable;fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  change 0<r at hr
  simp only [Q,finrank_euclideanSpace_fin,smul_eq_mul,Nat.reduceSub]
  rw [Real.norm_of_nonneg (by positivity),rpow_neg (by positivity),rpow_two]
  field_simp
  linarith

theorem gap (p q : Q) {b : ℝ} (hb : 0<b) :
    (‖q‖+1)^2 ≤ (2+2*(‖p‖+1)^2/b)*(‖q+p‖^2+b) := by
  have h : ‖q‖+1 ≤ ‖q+p‖+(‖p‖+1) := by
    have := norm_sub_le (q+p) p
    rw [add_sub_cancel_right] at this
    linarith
  calc
    _ ≤ (‖q+p‖+(‖p‖+1))^2 := pow_le_pow_left₀ (by positivity) h _
    _ ≤ 2*‖q+p‖^2+2*(‖p‖+1)^2 := by nlinarith [sq_nonneg (‖q+p‖-(‖p‖+1))]
    _ ≤ _ := by
      rw [add_mul,div_mul_eq_mul_div]
      field_simp
      nlinarith [mul_nonneg (sq_nonneg (‖p‖+1)) (sq_nonneg ‖q+p‖)]

theorem tail {a b : ℝ} (ha : 0≤a) (hb : 0<b) (p : Q) : Integrable (delta a b p) := by
  let C := ‖p‖*(2+‖p‖)
  let D := 2+2*‖(1:ℝ)‖^2/b
  let E := 2+2*(‖p‖+1)^2/b
  have hc : 0≤C := by unfold C; positivity
  have hd : 0≤D := by unfold D; positivity
  have he : 0≤E := by unfold E; positivity
  refine (radial.const_mul (C*D*E)).mono' (by apply Measurable.aestronglyMeasurable;unfold delta;fun_prop) ?_
  have hzero : ∀ᵐ q : Q,q≠0 := by simp [ae_iff]
  filter_upwards [hzero] with q hq
  have hr := norm_pos_iff.mpr hq
  have h₀ : 1/(‖q‖^2+a) ≤ 1/‖q‖^2 := one_div_le_one_div_of_le
    (by positivity) (by linarith)
  have h₁ : (‖q‖+1)^2/(‖q‖^2+b) ≤ D := by
    apply (div_le_iff₀ (by positivity)).mpr
    simpa [D] using gap 0 q hb
  have h₂ := (div_le_iff₀ (by positivity : 0<‖q+p‖^2+b)).mpr (gap p q hb)
  have h₃ : |‖q+p‖^2-‖q‖^2|/(‖q‖+1) ≤ C := by
    rw [div_le_iff₀ (by positivity),sq_sub_sq,abs_mul,abs_of_nonneg (by positivity : 0≤‖q+p‖+‖q‖)]
    have hs : |‖q+p‖-‖q‖| ≤ ‖p‖ := by simpa using abs_norm_sub_norm_le (q+p) q
    unfold C
    rw [mul_assoc,mul_comm (‖q+p‖+‖q‖)]
    exact mul_le_mul hs (by linarith [norm_add_le q p,mul_nonneg (norm_nonneg p) hr.le]) (by positivity) (by positivity)
  let r := ‖q‖
  let u := ‖q+p‖
  rw [Real.norm_eq_abs]
  calc
    _ = |u^2-r^2|/((r^2+a)*(r^2+b)*(u^2+b)) := by
      have hh : delta a b p q = (u^2-r^2)/((r^2+a)*(r^2+b)*(u^2+b)) := by
        unfold delta u r
        field_simp
        ring
      rw [hh,abs_div,abs_of_pos (by unfold u r;positivity : 0<(r^2+a)*(r^2+b)*(u^2+b))]
    _ = (|u^2-r^2|/(r+1))*((r+1)^2/(r^2+b))*((r+1)^2/(u^2+b))*
        (1/(r^2+a))*(1/(r+1)^3) := by
      unfold u r
      field_simp
    _ ≤ C*D*E*(1/r^2)*(1/(r+1)^3) := by
      unfold r u
      gcongr
    _ = _ := by unfold r;field_simp

end UV.ScalarRouting
