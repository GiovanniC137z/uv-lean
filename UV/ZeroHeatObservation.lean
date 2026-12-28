import UV.ZeroFlatHeatLaw
import UV.ZeroAveragedProbe
import UV.ZeroScoreCovariance

/-! Measurability and regularity of the heat-link partition with
an independent deterministic current. The auxiliary parameter t
does not multiply the original Maxwell field. -/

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

open UV.CellSpectrum UV.PhysicalShift UV.HeatLinkDeterminant

variable {D} {q : ℝ} (F : Standing D q) {r a m : ℝ} (hr : 0 < r) (ha : 0 < a)
  (hm : 0 < m) (s e : ℝ)

def combined (t : ℝ) (X : Sample) : UV.BoundedHop.Field where
  A x := e • field D s r X x + t • standingProfile F x
  ha := (continuous_const.smul (smooth D s hr X).continuous).add
    (continuous_const.smul (profile_regular F).1.continuous)
  M := ‖e‖ * (baseField D hr s X).M + ‖t‖ * 4
  hm := add_nonneg (mul_nonneg (norm_nonneg _) (baseField D hr s X).hm) (by positivity)
  hb x := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul]
    exact add_le_add (mul_le_mul_of_nonneg_left ((baseField D hr s X).hb x) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (profile_bound F x) (norm_nonneg _))

theorem combined_smooth (t : ℝ) (X : Sample) :
    ContDiff ℝ ∞ (combined F hr s e t X).A :=
  (contDiff_const.smul (smooth D s hr X)).add (contDiff_const.smul (profile_regular F).1)

theorem combined_periodic (t : ℝ) (X : Sample) :
    LatticePeriodic D.basis (combined F hr s e t X).A := by
  intro w x
  simp only [combined,periodic D s r X w x,(profile_regular F).2 w x]

def sampledShift (m : ℝ) (X : Sample) :=
  shiftedValue D.basis ha (probe F) (baseField D hr s X) e (blockBasis D) m

theorem shift_meas (m t : ℝ) :
    AEStronglyMeasurable (fun X => sampledShift F hr ha s e m X t) (commonGaussian 4) := by
  have he (X : Sample) : sampledShift F hr ha s e m X t =
      (scalarDet D ha (combined F hr s e t X) m 1 : ℂ) :=
    translated_vacuum ha (probe F) (baseField D hr s X) e t (combined F hr s e t X) 1
      (fun x => one_smul ℝ _) m D (combined_smooth F hr s e t X) (combined_periodic F hr s e t X)
  simp_rw [he]
  apply Measurable.aestronglyMeasurable
  apply Complex.continuous_ofReal.measurable.comp
  have hh : Measurable (Function.uncurry (fun X => (combined F hr s e t X).A)) :=
    (measurable_const.smul (base_meas D hr s)).add
      (measurable_const.smul ((profile_regular F).1.continuous.measurable.comp measurable_snd))
  exact vacuum_parameter D.basis measurable_const (fun _ => ha) measurable_const m hh
    (fun X => (combined F hr s e t X).ha) (spinBasis D 2)

def shiftedPartition (m : ℝ) :=
  meanValue D.basis ha (probe F) (blockBasis D) m (baseField D hr s) (commonGaussian 4) e

theorem partition_smooth (m : ℝ) :
    ContDiff ℝ ∞ (shiftedPartition F hr ha s e m) ∧
    ∀ n t, ‖iteratedDeriv n (shiftedPartition F hr ha s e m) t‖ ≤
      probeCost D.basis ha m 4 n :=
  mean_smooth D.basis ha (probe F) (blockBasis D) m (baseField D hr s)
    (fun w t => shift_meas F hr ha s w m t) e

theorem variation_continuous (m : ℝ) (n : ℕ) :
    Continuous (fun e => iteratedDeriv n (shiftedPartition F hr ha s e m) 0) :=
  mean_variations D.basis ha (probe F) (blockBasis D) m (baseField D hr s)
    (fun w t => shift_meas F hr ha s w m t) n 0

end UV.RelativeSoft.FlatPhoton