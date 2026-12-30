import UV.FermiCuspDensity

/-! Critical massless vacuum, first positive length moment and the
dominated differentiation of both extensions. -/
noncomputable section
open Set Real MeasureTheory
namespace UV.Length

def fixedPartition (h c θ : ℝ) := ∫ l in Ioi (0:ℝ), fixedLaw h c θ l
def modifiedPartition (h c s θ : ℝ) := ∫ l in Ioi (0:ℝ), extended h c s θ l
def fixedZ (h c θ : ℝ) := fixedPartition h c θ / ∫ l in Ioi (0:ℝ), baseLaw h c l
def rawFirst (h c : ℝ) := ∫ l in Ioi (0:ℝ), fixedLaw h c 0 l * l
def mean (h c : ℝ) := rawFirst h c / fixedPartition h c 0

theorem fixed_pos (h c θ : ℝ) {l : ℝ} (hl : 0 < l) : 0 < fixedLaw h c θ l := by
  unfold fixedLaw baseLaw
  positivity

theorem fixed_int {h c : ℝ} (hh : 0 < h) (hc : 0 < c) (θ : ℝ) :
    IntegrableOn (fixedLaw h c θ) (Ioi 0) := by
  refine (cap_int hc (by norm_num : (-1:ℝ) < -(1/2)) h).mono' ?_ ?_
  · exact (base_integrable hh hc).aestronglyMeasurable.mul
      (continuous_exp.comp_aestronglyMeasurable (measurable_log hh 0 θ))
  filter_upwards [ae_restrict_mem (s:=Ioi (0:ℝ)) measurableSet_Ioi] with l hl
  change 0 < l at hl
  rw [norm_of_nonneg (fixed_pos _ _ _ hl).le,fixedLaw,baseLaw,cap,mul_assoc,←exp_add,
    mul_left_comm (2*exp (growth h 0)),mul_assoc 2,←exp_add]
  have e : -c*l-c4 h/l^4+logTrace h l 0 θ ≤ growth h 0 + -(c/2)*l := by
    linarith [critical_trace hh hl θ,mul_pos hc hl]
  exact mul_le_mul_of_nonneg_left ((exp_le_exp.mpr e).trans
    (le_mul_of_one_le_left (exp_pos _).le (by norm_num))) (rpow_nonneg hl.le _)

theorem fixedPartition_pos {h c : ℝ} (hh : 0 < h) (hc : 0 < c) (θ : ℝ) :
    0 < fixedPartition h c θ :=
  UV.SewnScalar.positive_integral (fixed_int hh hc θ) (fun _ hl => fixed_pos _ _ _ hl)

theorem massless_Z_pos {h c : ℝ} (hh : 0 < h) (hc : 0 < c) (θ : ℝ) : 0 < fixedZ h c θ :=
  div_pos (fixedPartition_pos hh hc θ)
    (UV.SewnScalar.positive_integral (base_integrable hh hc) (by
      intro l hl; unfold baseLaw; positivity))

theorem cap_shift {h c l : ℝ} (hl : 0 < l) :
    cap h c (-(1/2)) l * l = cap h c (1/2) l := by
  unfold cap
  rw [show (1/2:ℝ) = -(1/2)+1 by norm_num,rpow_add hl,rpow_one]
  ring

theorem first_int {h c : ℝ} (hh : 0 < h) (hc : 0 < c) :
    IntegrableOn (fun l => fixedLaw h c 0 l * l) (Ioi 0) := by
  refine (cap_int hc (by norm_num : (-1:ℝ) < 1/2) h).mono'
    ((fixed_int hh hc 0).aestronglyMeasurable.mul measurable_id.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (s:=Ioi (0:ℝ)) measurableSet_Ioi] with l hl
  change 0 < l at hl
  have b := extension_bound hh hc hl (abs_one : |(1:ℝ)| = 1) (chart_zero hh hc)
  rw [extension_agrees (by simp : (1:ℝ)*0 = |(0:ℝ)|)] at b
  rw [norm_of_nonneg (mul_pos (fixed_pos _ _ _ hl) hl).le,← cap_shift hl]
  exact mul_le_mul_of_nonneg_right b hl.le

theorem mean_pos {h c : ℝ} (hh : 0 < h) (hc : 0 < c) : 0 < mean h c :=
  div_pos (UV.SewnScalar.positive_integral (first_int hh hc) fun _ hl => mul_pos
    (fixed_pos _ _ _ hl) hl) (fixedPartition_pos hh hc 0)

theorem modified_deriv {h c s : ℝ} (hh : 0 < h) (hc : 0 < c) (hs : |s| = 1) :
    HasDerivAt (modifiedPartition h c s) ((-(s/h)/2)*rawFirst h c) 0 := by
  have hv := (cap_int hc (by norm_num : (-1:ℝ) < 1/2) h).mul_const (rateCap h)
  have b (l : ℝ) (hl : 0 < l) (x : ℝ) (hx : x ∈ chart h c) :
      ‖extensionD h c s x l‖ ≤ cap h c (1/2) l * rateCap h := by
    rw [extensionD,norm_mul,norm_of_nonneg (extension_pos _ _ _ _ hl).le,
      ← cap_shift hl,mul_assoc]
    exact mul_le_mul (extension_bound hh hc hl hs hx) (rate_bound hh hl hs hx.1) (norm_nonneg _)
      (by unfold cap; positivity)
  have e := local_average (F:=extended h c s) (D:=extensionD h c s) (chart_open h c)
    (fun _ hx => extension_int hh hc hs hx) hv
    (fun _ hl _ hx => extension_derivative hh hl c s hx) b (chart_zero hh hc)
  have d := e.2
  simp_rw [extension_zero,integral_const_mul] at d
  exact d

end UV.Length
