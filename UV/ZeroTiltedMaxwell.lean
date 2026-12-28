import UV.ZeroMeasuredMean

/-! The actual probability used for the open observable. Its
null sets are exactly those of the original joint law and all
powers of the random column bound remain integrable. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.NextCurvatureLaw UV.HeatLinkMarks UV.HeatLinkGround
open UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.ResumeCurvatureRawBounds
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.ContinueCurvatureModes UV.HeatLinkMaxwell
open scoped Topology Classical ContDiff RealInnerProductSpace
namespace UV.RelativeSoft.FlatPhoton
attribute [local instance] Measure.Subtype.measureSpace
local notation "V" => OSFourSpace
variable (D : ChordFrame)


open UV.RelativeSoft.Chord

abbrev Draw := DepthPoint × Sample

def scalePower (n : ℕ) (y : Draw) := size y.1 y.2 ^ n

theorem scalePower_meas (n : ℕ) : Measurable (scalePower n) :=
  (((measurable_subtype_coe.comp measurable_fst).inv.pow_const 12).mul
    (chordSize_meas.comp measurable_snd)).pow_const n

theorem scalePower_pos (n : ℕ) (y : Draw) : 0 < scalePower n y :=
  pow_pos (zero_lt_one.trans_le (size_one ..)) _

variable (μ : Measure DepthPoint) [IsProbabilityMeasure μ] {κ m : ℝ}
  (hμ : RapidDepth μ) (hκ : 0 < κ) (hm : 0 < m) (s e : ℝ)

def relativeDensity (κ m : ℝ) (s e : ℝ) (y : Draw) :=
  gibbs D κ m s e y / partition D μ κ m s e

def tilted (κ m s e : ℝ) :=
  (μ.prod (commonGaussian 4)).withDensity (fun y => ENNReal.ofReal (relativeDensity D μ κ m s e y))

include hμ hκ hm

theorem density_positive (y : Draw) :
    0 < relativeDensity D μ κ m s e y :=
  div_pos (gibbs_real D hκ hm s e y.1 y.2).1 (partition_pos D μ hμ hκ hm s e)

omit [IsProbabilityMeasure μ] in
theorem density_integrable :
    Integrable (relativeDensity D μ κ m s e) (μ.prod (commonGaussian 4)) :=
  (gibbs_integrable D μ hμ hκ hm s e).div_const _

theorem tilted_probability : IsProbabilityMeasure (tilted D μ κ m s e) := by
  constructor
  rw [tilted,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal (density_integrable D μ hμ hκ hm s e)
      (ae_of_all _ fun y => (density_positive D μ hμ hκ hm s e y).le)]
  unfold relativeDensity
  rw [integral_div,show (∫ y, gibbs D κ m s e y ∂μ.prod (commonGaussian 4)) =
    partition D μ κ m s e from rfl,div_self (partition_pos D μ hμ hκ hm s e).ne',
    ENNReal.ofReal_one]

theorem tilted_dominates :
    μ.prod (commonGaussian 4) ≪ tilted D μ κ m s e :=
  withDensity_absolutelyContinuous'
    (density_integrable D μ hμ hκ hm s e).aemeasurable.ennreal_ofReal
    (ae_of_all _ fun y => (ENNReal.ofReal_pos.mpr (density_positive D μ hμ hκ hm s e y)).ne')

theorem tilted_moment (n : ℕ) :
    Integrable (scalePower n) (tilted D μ κ m s e) := by
  obtain ⟨B,hB,h⟩ := gibbs_bound D hκ hm s e
  have hz := partition_pos D μ hμ hκ hm s e
  have hi : Integrable (fun y => relativeDensity D μ κ m s e y * scalePower n y)
      (μ.prod (commonGaussian 4)) := by
    apply ((joint_moment hμ hB 0 n).div_const (partition D μ κ m s e)).mono'
      ((density_integrable D μ hμ hκ hm s e).aestronglyMeasurable.mul
        (scalePower_meas n).aestronglyMeasurable)
    apply ae_of_all
    intro y
    rw [Pi.mul_apply,Real.norm_of_nonneg (mul_pos (density_positive D μ hμ hκ hm s e y)
      (scalePower_pos n y)).le,pow_zero,mul_one,relativeDensity,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (h y.1 y.2)) (scalePower_pos n y).le) hz.le
  apply (integrable_withDensity_iff_integrable_smul₀'
    (density_integrable D μ hμ hκ hm s e).aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mpr
  simpa only [ENNReal.toReal_ofReal (density_positive D μ hμ hκ hm s e _).le,
    smul_eq_mul] using hi

end UV.RelativeSoft.FlatPhoton