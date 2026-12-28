import UV.ZeroHeatObservation

/-! Exact identity for the measured real mode at arbitrary charge.
The coefficient at zero is the connected deterministic Wilson
response. The same harmonic factor appears on each external leg. -/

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

def fieldResponse (q a s : ℝ) := s * responseStep q a

def heatRead (m : ℝ) :=
  UV.MaxwellTranslation.variance (reading F) (fun X => heatWeight D hr ha s e m X)

theorem zero_probe (m : ℝ) :
    shiftedPartition F hr ha s e m 0 =
      ((∫ X, heatWeight D hr ha s e m X ∂commonGaussian 4 : ℝ) : ℂ) := by
  rw [←integral_complex_ofReal]
  apply integral_congr_ae
  exact ae_of_all _ fun X =>
    translated_vacuum ha (probe F) (baseField D hr s X) e 0 (baseField D hr s X) e
      (fun x => by rw [zero_smul,add_zero]) m D (smooth D s hr X) (periodic D s _ X)

theorem zero_coupling (m : ℝ) :
    shiftedPartition F hr ha s 0 m = fun t => (scalarDet D ha (probe F) m t : ℂ) := by
  funext t
  have he (X : Sample) : sampledShift F hr ha s 0 m X t = (scalarDet D ha (probe F) m t : ℂ) :=
    translated_vacuum ha (probe F) (baseField D hr s X) 0 t (probe F) t
      (fun x => by rw [zero_smul,zero_add]) m D (profile_regular F).1 (profile_regular F).2
  change (∫ X, sampledShift F hr ha s 0 m X t ∂commonGaussian 4) = _
  simp_rw [he]
  simp [Measure.real_def]

theorem heat_shift (m t : ℝ) :
    (∫ X, (heatWeight D hr ha s e m (translate (scoreWave F) t X) : ℂ) ∂commonGaussian 4) =
    shiftedPartition F hr ha s e m (e*fieldResponse q r s*t) := by
  apply integral_congr_ae
  filter_upwards [field_translated F t hr s] with X hx
  let Y := translate (scoreWave F) t X
  symm
  refine translated_vacuum ha (probe F) (baseField D hr s X) e (e*fieldResponse q r s*t)
    (baseField D hr s Y) e (fun x => ?_) m D (smooth D s hr Y) (periodic D s _ Y)
  change e • field D s r (translate (scoreWave F) t X) x =
      e • field D s r X x + (e*fieldResponse q r s*t) • standingProfile F x
  rw [hx,smul_add,smul_smul,fieldResponse,
    show e*(s*(t*responseStep q r)) = e*(s*responseStep q r)*t by ring]

include hm

theorem heat_lower : 1 ≤ ‖shiftedPartition F hr ha s e m 0‖ := by
  have h := heat_partition D hr ha hm s e
  rw [zero_probe,Complex.norm_real,Real.norm_of_nonneg (zero_le_one.trans h)]
  exact h

theorem heat_ne : shiftedPartition F hr ha s e m 0 ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le (heat_lower F hr ha hm s e))

theorem heat_covariance :
    heatRead F hr ha s e m = (((q^2)⁻¹:ℝ):ℂ) +
      ((e*fieldResponse q r s:ℝ):ℂ)^2 * connected (shiftedPartition F hr ha s e m) :=
  exact_variance _ _ _ (wave_score F) (heat_bounded D hr ha hm s e)
    (reading_mean F).2 (reading_square F).2 _ (partition_smooth F hr ha s e m).1
    (heat_shift F hr ha s e m) (heat_ne F hr ha hm s e)

theorem connected_continuous :
    Continuous (fun e => connected (shiftedPartition F hr ha s e m)) := by
  have h₀ : Continuous (fun e => shiftedPartition F hr ha s e m 0) := by
    simpa only [iteratedDeriv_zero] using variation_continuous F hr ha s m 0
  have hn := heat_ne F hr ha hm s
  exact ((variation_continuous F hr ha s m 2).div h₀ hn).sub
    (((variation_continuous F hr ha s m 1).div h₀ hn).pow 2)

end UV.RelativeSoft.FlatPhoton