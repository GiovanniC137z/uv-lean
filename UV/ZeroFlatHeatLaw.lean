import UV.ZeroWaveProfile
import UV.HeatLinkFixedSource

/-! The original full Maxwell law on an arbitrary flat period
cell, with arbitrary fixed positive attenuation length and charged
width. The zero mode is kept fixed. -/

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

set_option maxHeartbeats 1200000

open UV.ContinueCurvatureGaussian UV.MaxwellTranslation UV.ResumeCurvatureRawIdentity

open UV.CellSpectrum UV.HeatLinkDeterminant

variable {r a m : ℝ} (hr : 0 < r) (ha : 0 < a) (hm : 0 < m) (s e : ℝ)

def baseField (X : Sample) : UV.BoundedHop.Field where
  A := field D s r X
  ha := (smooth D s hr X).continuous
  M := 2*(|s| * ‖fun i : Fin 4 => component D r (osAxis i) X‖)
  hm := by positivity
  hb x := by
    let f := fun i : Fin 4 => component D r (osAxis i) X
    have h (i : Fin 4) : ‖field D s r X x i‖ ≤ |s| * ‖f‖ := by
      change ‖s * f i (coverPoint (pull D x))‖ ≤ _
      rw [norm_mul,Real.norm_eq_abs s]
      exact mul_le_mul_of_nonneg_left ((ContinuousMap.norm_coe_le_norm (f i) _).trans
        (norm_le_pi_norm f i)) (abs_nonneg _)
    apply le_of_sq_le_sq _ (by positivity)
    rw [EuclideanSpace.norm_sq_eq]
    apply (Finset.sum_le_sum (s:=Finset.univ)
      (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2)).trans
    change ∑ _ : Fin 4, (|s| * ‖f‖)^2 ≤ (2*(|s| * ‖f‖))^2
    simp
    nlinarith

theorem base_meas :
    Measurable (fun p : Sample × V => (baseField D hr s p.1).A p.2) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).measurable.comp
  exact measurable_pi_lambda _ fun i => (measurable_const (a := s)).mul
    (component_parameter D measurable_const (fun _ => hr) measurable_fst
      ((pull D).continuous.measurable.comp measurable_snd) (osAxis i))

def heatWeight (m : ℝ) (X : Sample) :=
  scalarDet D ha (baseField D hr s X) m e

def upper (a m : ℝ) := exp ((periodSquare D.basis a).toReal/(2*m^2))

theorem heat_meas (m : ℝ) : Measurable (heatWeight D hr ha s e m) :=
  vacuum_parameter D.basis measurable_const (fun _ => ha) measurable_const m
    (A:=field D s r) (base_meas D hr s) (fun X => (smooth D s hr X).continuous) (spinBasis D 2)

include hm

theorem heat_bounds (X : Sample) :
    1 ≤ heatWeight D hr ha s e m X ∧ heatWeight D hr ha s e m X ≤ upper D a m :=
  fixed_vacuum_bounds ha hm e (smooth D s hr X).continuous (periodic D s _ X) (spinBasis D 2)

theorem heat_bounded :
    Bounded (fun X => (heatWeight D hr ha s e m X : ℂ)) := by
  refine ⟨Complex.continuous_ofReal.measurable.comp (heat_meas D hr ha s e m),upper D a m,fun X => ?_⟩
  obtain ⟨hl,hu⟩ := heat_bounds D hr ha hm s e X
  rwa [Complex.norm_real,Real.norm_of_nonneg (zero_le_one.trans hl)]

theorem heat_partition :
    1 ≤ ∫ X, heatWeight D hr ha s e m X ∂commonGaussian 4 := by
  have hi : Integrable (heatWeight D hr ha s e m) (commonGaussian 4) := by
    apply (integrable_const (upper D a m)).mono' (heat_meas D hr ha s e m).aestronglyMeasurable
    exact ae_of_all _ fun X => by
      obtain ⟨hl,hu⟩ := heat_bounds D hr ha hm s e X
      rwa [Real.norm_of_nonneg (zero_le_one.trans hl)]
  simpa [Measure.real_def] using integral_mono (integrable_const 1) hi
    (fun X => (heat_bounds D hr ha hm s e X).1)

end UV.RelativeSoft.FlatPhoton