import UV.AxialHeatPair

/-! The surface contribution has a nonzero first variation on the range of the neutral resolvent. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace UV.AxialGreen

open UV.CollarEigenmode UV.ExpandedNeutralRadial UV.RoughCurvature UV.QuarticTrace
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
local notation "μ" => radialMeasure
local notation "J" => Ioc (0:ℝ) 1
local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure,volume_Ioc]⟩
variable {r s d b z w t v : ℝ}

variable {α β : Type} {a : ℝ}


def contact (r : ℝ) := r^2*collarDepth r

theorem circle_ae : ∀ᵐ r ∂μ,r∈Ioo (0:ℝ) 1 := by
  rw [radial_measure_eq_open]
  exact ae_restrict_mem measurableSet_Ioo

theorem contact_bound (hr : r∈J) : 0≤contact r ∧ contact r*r≤1 := by
  refine ⟨mul_nonneg (sq_nonneg _) (depth_pos hr),?_⟩
  have h := hr.1
  dsimp only [contact,collarDepth]
  field_simp
  nlinarith [pow_pos h 3]

theorem surface_bound (ha : a≠0) (hr : r∈J) :
    |(gap 0 a r 0/ |a|)| ≤ contact r := by
  have h := abs_pos.mpr ha
  have hv := depth_pos hr
  simp only [gap,wave,abs_zero,neg_zero,zero_mul,exp_zero,mul_one,sub_zero]
  have hu : exp (-|a| * collarDepth r)≤1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hv)
  rw [abs_div,abs_abs,abs_of_nonneg (sub_nonneg.mpr (mul_le_of_le_one_right (sq_nonneg _) hu)),
    div_le_iff₀ h,contact]
  nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp (-|a| * collarDepth r)) (sq_nonneg r)]

theorem surface_limit (r : ℝ) :
    Tendsto (fun a => gap 0 a r 0/ |a|) (𝓝[≠] 0) (𝓝 (contact r)) := by
  have h := (((hasDerivAt_id' (0:ℝ)).neg.mul_const (collarDepth r)).exp).tendsto_slope_zero_right
  have h' := (h.comp (tendsto_abs_nhdsNE_zero (G:=ℝ))).const_mul (-(r^2))
  simp only [Pi.neg_apply,neg_zero,zero_mul,exp_zero,one_mul,neg_mul,Function.comp_def,zero_add,smul_eq_mul] at h'
  convert h' using 1
  · funext a
    simp only [gap,wave,abs_zero,neg_zero,zero_mul,exp_zero,mul_one,sub_zero]
    ring_nf
  · unfold contact;congr 1;ring

def tested (x : RealRadialL2) (r : ℝ) := contact r*neutralResponse x r

theorem tested_cap :
    ∃ C : ℝ,0≤C ∧ ∀ x : RealRadialL2,∀ r∈J,‖tested x r‖ ≤ C*‖x‖ := by
  obtain ⟨C,hC,h⟩ := neutralResponse_linear_bound
  refine ⟨C,hC,fun x r hr => ?_⟩
  rw [tested,Real.norm_eq_abs,abs_mul,abs_of_nonneg (contact_bound hr).1]
  refine (mul_le_mul_of_nonneg_left (h x r hr) (contact_bound hr).1).trans ?_
  rw [mul_left_comm]
  exact mul_le_of_le_one_right (by positivity) (contact_bound hr).2

theorem tested_int (x : RealRadialL2) : Integrable (tested x) μ := by
  obtain ⟨C,_,h⟩ := tested_cap
  have hm : Measurable (tested x) :=
    (show Measurable contact by unfold contact collarDepth;fun_prop).mul (neutralResponse_continuous x).measurable
  exact (integrable_const (C*‖x‖)).mono' hm.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ hr => h x _ hr)

end UV.AxialGreen
