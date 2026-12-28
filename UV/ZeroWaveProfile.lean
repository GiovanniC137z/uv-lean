import UV.ZeroWaveTranslated
import UV.ZeroHeatRestore

/-! The spatial and carrier quadratures are real, smooth,
periodic and bounded in norm by four, independently of the
frequency. No derivative of a Fourier wave enters this bound. -/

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

variable {D} {q : ℝ} (F : Standing D q)

include F

theorem wave_positive : 0 < q := by
  rw [←F.left]
  exact norm_pos_iff.mpr fun h => F.k.property (D.mom_inj (h.trans D.zero.symm))

theorem response_positive (r : ℝ) : 0 < responseStep q r := by
  have := wave_positive F
  unfold responseStep
  positivity

omit F

theorem profile_regular :
    ContDiff ℝ ∞ (standingProfile F) ∧ LatticePeriodic D.basis (standingProfile F) := by
  let s := (responseStep q 1)⁻¹
  obtain ⟨X,hx⟩ := (field_translated F 1 zero_lt_one s).exists
  let Y := translate (scoreWave F) 1 X
  have he : standingProfile F = field D s 1 Y - field D s 1 X := by
    funext x
    rw [Pi.sub_apply,show Y=translate (scoreWave F) 1 X from rfl,hx,one_mul,
      show s*responseStep q 1=1 from inv_mul_cancel₀ (response_positive F 1).ne',
      one_smul,add_sub_cancel_left]
  rw [he]
  refine ⟨(smooth D s zero_lt_one Y).sub (smooth D s zero_lt_one X),?_⟩
  intro w x
  simp only [Pi.sub_apply,periodic D s 1 Y w x,periodic D s 1 X w x]

theorem profile_bound (x : V) : ‖standingProfile F x‖ ≤ 4 := by
  have hc : |F.c| ≤ 1 := abs_le.mpr ⟨by nlinarith [F.unit,sq_nonneg F.d],
    by nlinarith [F.unit,sq_nonneg F.d]⟩
  have hd : |F.d| ≤ 1 := abs_le.mpr ⟨by nlinarith [F.unit,sq_nonneg F.c],
    by nlinarith [F.unit,sq_nonneg F.c]⟩
  have unit (a : ℝ) (k : MeanZeroMode) (u : UnitVector V) (ha : |a| ≤ 1) :
      ‖(a * modeOnCover k (pull D x)) • u.val‖ ≤ 2 := by
    rw [norm_smul,u.property,mul_one,norm_mul,Real.norm_eq_abs a,←realTorusMode_cover_eq]
    refine (mul_le_of_le_one_left (norm_nonneg _) ha).trans
      (((ContinuousMap.norm_coe_le_norm _ _).trans (realTorusMode_norm_bound k)).trans ?_)
    norm_num [Real.sqrt_le_iff]
  exact (norm_add_le _ _).trans ((add_le_add (unit _ _ _ hc) (unit _ _ _ hd)).trans_eq
    (by norm_num : (2:ℝ)+2 = 4))

def probe : UV.BoundedHop.Field :=
  ⟨standingProfile F,(profile_regular F).1.continuous,4,by norm_num,profile_bound F⟩

end UV.RelativeSoft.FlatPhoton