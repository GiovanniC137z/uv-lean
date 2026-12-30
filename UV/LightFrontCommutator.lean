import UV.LightFrontSolidAngle

/-! Identification of the real spherical integral with the full
complex commutator before any angular or radial operations. -/
noncomputable section
namespace UV.PortLightFront
open MeasureTheory Set UV.SectorPlane UV.ContinueRigidLaw Complex
open scoped RealInnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable {E : Ω → ℝ} {k : Ω → Spatial}

def freq (E : Ω → ℝ) (k : Ω → Spatial) (t : ℝ) (x : Spatial) (ω : Ω) :=
  exp (((⟪k ω,x⟫ - E ω*t:ℝ):ℂ)*I)
def W (E : Ω → ℝ) (k : Ω → Spatial) (t : ℝ) (x : Spatial) :=
  ∫ ω,freq E k t x ω ∂μ

variable [IsFiniteMeasure μ]

theorem phase (hE : Measurable E) (hk : Measurable k) (t : ℝ) (x : Spatial) :
    I*(W μ E k t x - W μ E k (-t) (-x)) =
      ((2*∫ ω,Real.sin (E ω*t - ⟪k ω,x⟫) ∂μ : ℝ):ℂ) := by
  have hi (s : ℝ) (y : Spatial) : Integrable (freq E k s y) μ := by
    refine (integrable_const (1:ℝ)).mono' ?_ ?_
    · apply Measurable.aestronglyMeasurable
      have hm : Measurable (fun ω => ⟪k ω,y⟫) := (continuous_id.inner continuous_const).measurable.comp hk
      unfold freq;fun_prop
    · filter_upwards with ω
      rw [freq,norm_exp_ofReal_mul_I]
  rw [W,W,←integral_sub (hi t x) (hi (-t) (-x)),←integral_const_mul,
    ←integral_const_mul,←integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with ω
  rw [freq,freq,inner_neg_right,mul_neg,show -⟪k ω,x⟫ - -(E ω*t)=E ω*t-⟪k ω,x⟫ by ring,
    show ⟪k ω,x⟫-E ω*t = -(E ω*t-⟪k ω,x⟫) by ring,
    ofReal_neg,Complex.exp_mul_I,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,
    ofReal_mul,ofReal_sin,ofReal_ofNat]
  linear_combination -2*Complex.sin ((E ω*t-⟪k ω,x⟫:ℝ):ℂ)*I_sq

omit [IsFiniteMeasure μ] in
def Jbar (E : Ω → ℝ) (k : Ω → Spatial) (t r : ℝ) :=
  (∫ n : Direction,I*(W μ E k t (r • n.val)-W μ E k (-t) (-(r • n.val))) ∂solidAngle) /
    ((4*Real.pi:ℝ):ℂ)

theorem full_derivative (hE : Measurable E) (hk : Measurable k) (t r : ℝ) :
    HasDerivAt (fun z : ℝ => (z:ℂ)*Jbar μ E k t z)
      ((2*∫ ω,Real.sin (E ω*t)*Real.cos (r*‖k ω‖) ∂μ : ℝ):ℂ) r := by
  have e (z : ℝ) : Jbar μ E k t z = (spherical μ E k t z:ℂ) := by
    unfold Jbar spherical
    simp_rw [phase μ hE hk]
    rw [integral_complex_ofReal,integral_const_mul,ofReal_div]
  simp_rw [e,←Complex.ofReal_mul]
  exact (wave_derivative μ hE hk t r).ofReal_comp

end UV.PortLightFront
