import UV.CriticalWilsonMixedNormMinkowski

/-! A common square-root moment constant for all centered Gaussian readouts, including zero variance. Both exponential signs are evaluated on the same sample. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.CriticalWilson.MixedNorm

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.BoundedHop
open UV.WilsonCharge ProbabilityTheory
open UV.HeatLinkMaxwell UV.ContinueCurvatureGaussian UV.ResumeCurvatureRawBounds
open UV.NextCurvatureLaw UV.HeatLinkGround UV.ContinueCurvatureModes UV.ResumeCurvatureRawIdentity
open UV.RelativeSoft.FlatPhoton
open scoped NNReal
local notation "V" => OSFourSpace
local notation "μ₄" => commonGaussian 4
variable {p : ℝ} (hp : 1 ≤ p)

def cost (C : ℝ) := 2*exp (4*C)

theorem cost_pos (C : ℝ) : 0 < cost C := by unfold cost; positivity

include hp in
theorem split (y : ℝ) : |y|^p ≤ (√p)^p * (exp (√p*y) + exp (-√p*y)) := by
  have ep := zero_lt_one.trans_le hp
  have s : 0 < √p := by positivity
  have v : |y| ≤ √p*exp (|y|/√p) :=
    (div_le_iff₀' s).mp (by linarith only [add_one_le_exp (|y|/√p)])
  apply (Real.rpow_le_rpow (abs_nonneg y) v ep.le).trans
  rw [Real.mul_rpow s.le (exp_pos _).le,←Real.exp_mul,
    show |y|/√p*p=√p*|y| by field_simp;rw [sq_sqrt ep.le]]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total 0 y with h|h
  · rw [abs_of_nonneg h]
    exact le_add_of_nonneg_right (exp_pos _).le
  · rw [abs_of_nonpos h,mul_neg,neg_mul]
    exact le_add_of_nonneg_left (exp_pos _).le

include hp in
theorem gaussian {C : ℝ} {Y : Sample → ℝ} (h : Normal C Y) :
    Cap μ₄ p (fun X => ‖Y X‖ₑ) (ENNReal.ofReal (cost C * √p)) := by
  have ep := zero_lt_one.trans_le hp
  have pc := cost_pos C
  refine ⟨h.meas.enorm,?_⟩
  obtain ⟨v,hv,law⟩ := h
  let Z (t : ℝ) (x : Sample) := exp (t * Y x)
  have iz (t : ℝ) : Integrable (Z t) μ₄ :=
    law.integrable_comp_of_integrable (integrable_exp_mul_gaussianReal t)
  have mz (t : ℝ) : ∫ x, Z t x ∂μ₄ = exp (0*t+(v:ℝ)*t^2/2) :=
    mgf_gaussianReal law.map_eq t
  let U (X : Sample) := (√p)^p * (Z (√p) X + Z (-√p) X)
  have i : Integrable U μ₄ := ((iz _).add (iz _)).const_mul _
  have a (X : Sample) : ‖Y X‖ₑ ^ p ≤ ENNReal.ofReal (U X) := by
    rw [←ofReal_norm_eq_enorm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) ep.le,Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (split hp _)
  apply (lintegral_mono a).trans
  rw [←ofReal_integral_eq_lintegral_ofReal i (Eventually.of_forall (fun X => by
    change 0 ≤ U X; unfold U Z;positivity)),ENNReal.ofReal_rpow_of_nonneg (by positivity) ep.le]
  apply ENNReal.ofReal_le_ofReal
  unfold U
  rw [integral_const_mul,integral_add (iz _) (iz _),mz,mz,neg_sq,sq_sqrt ep.le,
    zero_mul,zero_mul,zero_add,←two_mul,Real.mul_rpow pc.le (by positivity),mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold cost
  rw [Real.mul_rpow (by norm_num) (exp_pos _).le,←Real.exp_mul]
  apply mul_le_mul _ _ (exp_pos _).le (by positivity)
  · simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hp
  · exact exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hv ep.le])


end UV.CriticalWilson.MixedNorm
