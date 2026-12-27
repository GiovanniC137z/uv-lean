import UV.ZeroTiltedMaxwell

/-! A normalized positive tilt on the actual Maxwell and geometric
depth product. The hypotheses are pointwise control of the
unnormalized density and the original rapid depth law. -/

noncomputable section
open MeasureTheory Filter UV.SectorPlane UV.RelativeSoft UV.HeatLinkMarks
open UV.CellSpectrum Matrix
open scoped Topology ComplexInnerProductSpace ComplexConjugate Matrix.Norms.L2Operator
namespace UV.RelativeSpectrum

set_option maxHeartbeats 1300000


open UV.RelativeSoft.Chord UV.RelativeSoft.FlatPhoton UV.HeatLinkGround
open UV.FurtherCurvatureShell UV.HeatLinkMaxwell UV.NextCurvatureLaw
open UV.ContinueRelativeSpectralMoment
attribute [local instance] Measure.Subtype.measureSpace

local notation "V" => OSFourSpace
open Real Set

structure Controlled (f : Draw → ℝ) : Prop where
  measurable : Measurable f
  pos : ∀ y, 0 < f y
  bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ y : Draw, |f y| ≤ exp (B/y.1.val^2)

variable (μ : Measure DepthPoint) [IsProbabilityMeasure μ] (hμ : RapidDepth μ)
  (f : Draw → ℝ) (hf : Controlled f)

def mass := ∫ y, f y ∂μ.prod (commonGaussian 4)

def weight (y : Draw) := f y / mass μ f

def weighted := (μ.prod (commonGaussian 4)).withDensity (fun y => ENNReal.ofReal (weight μ f y))

include hμ hf

omit [IsProbabilityMeasure μ] in
theorem controlled_integrable : Integrable f (μ.prod (commonGaussian 4)) := by
  obtain ⟨B,hB,h⟩ := hf.bound
  have hi : Integrable (fun r : DepthPoint => exp (B/r.val^2)) μ := by
    simpa only [pow_zero,mul_one] using hμ B hB 0
  exact (hi.comp_fst _).mono' hf.measurable.aestronglyMeasurable
    (ae_of_all _ fun y => (Real.norm_eq_abs _).le.trans (h y))

theorem mass_positive : 0 < mass μ f := by
  apply (integral_pos_iff_support_of_nonneg (fun y => (hf.pos y).le)
    (controlled_integrable μ hμ f hf)).mpr
  have he : Function.support f = univ := Set.eq_univ_of_forall fun y => (hf.pos y).ne'
  rw [he,measure_univ]
  exact zero_lt_one

theorem weight_positive (y : Draw) : 0 < weight μ f y :=
  div_pos (hf.pos y) (mass_positive μ hμ f hf)

omit [IsProbabilityMeasure μ] in
theorem weight_integrable : Integrable (weight μ f) (μ.prod (commonGaussian 4)) :=
  (controlled_integrable μ hμ f hf).div_const _

theorem weighted_probability : IsProbabilityMeasure (weighted μ f) := by
  constructor
  rw [weighted,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal (weight_integrable μ hμ f hf)
      (ae_of_all _ fun y => (weight_positive μ hμ f hf y).le)]
  unfold weight
  rw [integral_div,show (∫ y, f y ∂μ.prod (commonGaussian 4)) =
    mass μ f from rfl,div_self (mass_positive μ hμ f hf).ne',
    ENNReal.ofReal_one]

theorem weighted_dominates :
    μ.prod (commonGaussian 4) ≪ weighted μ f :=
  withDensity_absolutelyContinuous'
    (weight_integrable μ hμ f hf).aemeasurable.ennreal_ofReal
    (ae_of_all _ fun y => (ENNReal.ofReal_pos.mpr (weight_positive μ hμ f hf y)).ne')

theorem weighted_moment (n : ℕ) :
    Integrable (scalePower n) (weighted μ f) := by
  obtain ⟨B,hB,h⟩ := hf.bound
  have hz := mass_positive μ hμ f hf
  have hi : Integrable (fun y => weight μ f y * scalePower n y)
      (μ.prod (commonGaussian 4)) := by
    apply ((joint_moment hμ hB 0 n).div_const (mass μ f)).mono'
      ((weight_integrable μ hμ f hf).aestronglyMeasurable.mul
        (scalePower_meas n).aestronglyMeasurable)
    apply ae_of_all
    intro y
    rw [Pi.mul_apply,Real.norm_of_nonneg (mul_pos (weight_positive μ hμ f hf y)
      (scalePower_pos n y)).le,pow_zero,mul_one,weight,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (h y)) (scalePower_pos n y).le) hz.le
  apply (integrable_withDensity_iff_integrable_smul₀'
    (weight_integrable μ hμ f hf).aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mpr
  simpa only [ENNReal.toReal_ofReal (weight_positive μ hμ f hf _).le,
    smul_eq_mul] using hi

end UV.RelativeSpectrum