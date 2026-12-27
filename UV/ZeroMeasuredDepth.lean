import UV.ZeroDampedBlock
import UV.RevisionSpectrumRadialMarks

/-! The same law controls the determinant and both external
moments. It can be an atom at any positive depth or the continuous
minimizing distribution supplied by the radial problem. -/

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
open UV.ContinueCollarHSIdentity (radialMeasure)

def RapidDepth (μ : Measure DepthPoint) : Prop :=
  ∀ (B : ℝ), 0 ≤ B → ∀ n : ℕ, Integrable (fun r : DepthPoint =>
    exp (B/r.val^2) * (r.val⁻¹)^n) μ

theorem depth_atom (r : DepthPoint) : RapidDepth (Measure.dirac r) :=
  fun _ _ _ => integrable_dirac (enorm_lt_top _)

def groundLaw (u : ℝ → ℝ) : Measure DepthPoint :=
  volume.withDensity (fun r : DepthPoint => ENNReal.ofReal (u r.val ^ 2))

theorem ground_law {u : ℝ → ℝ} (mass : (∫ r, u r^2 ∂radialMeasure) = 1)
    {a B : ℝ} (ha : 0 < a) (hb : 0 < B)
    (cap : ∀ r ∈ Ioc (0:ℝ) 1, u r^2 ≤ B*exp (-a/r^3)) :
    IsProbabilityMeasure (groundLaw u) ∧ RapidDepth (groundLaw u) := by
  let w := fun r : DepthPoint => u r.val ^ 2
  have h : (∫ r, w r) = 1 := by
    rw [show w = fun r : DepthPoint => u r.val^2 from rfl,
      integral_subtype measurableSet_Ioc (fun r => u r^2)]
    exact mass
  have hi : Integrable w := by
    by_contra hn
    exact zero_ne_one ((integral_undef hn).symm.trans h)
  have hw : IntegrableOn (fun r => u r^2) (Ioc (0:ℝ) 1) :=
    (integrableOn_iff_comap_subtypeVal measurableSet_Ioc).mpr hi
  obtain ⟨K,hK⟩ := density_cap ha hb cap
  have ht r (hr : r ∈ Ioc (0:ℝ) 1) : u r^2 ≤ |K| * r^4 * exp (-(a/2)/r^3) := by
    have he := hK ⟨r,hr⟩
    change ‖u r^2‖ ≤ _ at he
    rw [Real.norm_of_nonneg (sq_nonneg _)] at he
    apply he.trans
    rw [mul_assoc,div_eq_mul_inv (-(a/2)),inv_pow]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  constructor
  · constructor
    rw [groundLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _),h,
      ENNReal.ofReal_one]
  intro C hC n
  have hm : IntegrableOn (fun r => u r^2 * exp (C/r^2) * (r⁻¹)^n) (Ioc (0:ℝ) 1) :=
    UV.ThermalPair.thermal_depth_moments (A:=a/2) (B:=(a/2)/2) (by linarith)
      (by positivity) (abs_nonneg K) (by norm_num : (0:ℝ)<1)
      (Z₀:=exp (C*(2*C/(a/2))^2)) (exp_pos _).le (fun r => u r^2) (fun r => exp (C/r^2))
      hw (fun _ _ => sq_nonneg _) (fun r hr _ => ht r hr) (by fun_prop)
      (fun r hr => ⟨(exp_pos _).le,UV.RevisionSpectrum.radial_quadratic_absorption
        (half_pos ha) hC hr.1⟩) n
  apply (integrable_withDensity_iff_integrable_smul₀' hi.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mpr
  simpa only [w,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,mul_assoc,
    Function.comp_apply] using (integrableOn_iff_comap_subtypeVal measurableSet_Ioc).mp hm

variable {μ : Measure DepthPoint} (hμ : RapidDepth μ)
include hμ

theorem joint_moment {B : ℝ} (hB : 0 ≤ B) (n k : ℕ) :
    Integrable (fun y : DepthPoint × Sample =>
      exp (B/y.1.val^2) * (y.1.val⁻¹)^n * size y.1 y.2 ^ k) (μ.prod (commonGaussian 4)) := by
  have h := (hμ B hB (n + 12*k)).mul_prod (chord_moments k)
  apply h.congr
  filter_upwards with y
  simp only [size,pow_add,pow_mul,mul_pow,mul_assoc]

end UV.RelativeSoft.FlatPhoton