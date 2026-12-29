import UV.CriticalWilsonAngle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Real Fourier waves keep the sign convention of the two standing waves at opposite reciprocal labels. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.FurtherCurvatureShell
open UV.NextCurvatureLaw UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open scoped RealInnerProductSpace
local notation "V" => OSFourSpace
variable (D:ChordFrame) {r:ℝ} (hr:0<r) (r1:r≤1)
open UV.RelativeSoft.FlatPhoton


def wave (k:MeanZeroMode) (t:ℝ) :=
  if 0<k.1 (firstActive k) then √2*Real.cos t else -(√2*Real.sin t)
def speed (k:MeanZeroMode) (t:ℝ) :=
  if 0<k.1 (firstActive k) then √2*(-Real.sin t) else -(√2*Real.cos t)

variable (k:MeanZeroMode)

theorem wave_eq (x:V):modeOnCover k (pull D x)=wave k ⟪D.mom k,x⟫:=by
  have h:D.mom (-k.val) = -D.mom k:=by simpa using D.sub 0 k
  unfold modeOnCover wave
  split <;> simp [FlatPhoton.phase,h,inner_neg_left]

theorem wave_der (t:ℝ):HasDerivAt (wave k) (speed k t) t:=by
  unfold wave speed
  split_ifs
  · exact (Real.hasDerivAt_cos t).const_mul _
  · exact ((Real.hasDerivAt_sin t).const_mul _).neg

theorem wave_cont : Continuous (wave k):=continuous_iff_continuousAt.mpr fun x=>(wave_der k x).continuousAt
theorem speed_cont : Continuous (speed k):=by
  unfold speed
  split_ifs <;> fun_prop

theorem wave_le (t:ℝ):|wave k t|≤√2:=by
  unfold wave
  split
  · rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_of_le_one_right (sqrt_nonneg _) (abs_cos_le_one _)
  · rw [abs_neg,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_of_le_one_right (sqrt_nonneg _) (abs_sin_le_one _)

theorem speed_le (t:ℝ):|speed k t|≤√2:=by
  unfold speed
  split
  · rw [abs_mul,abs_neg,abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_of_le_one_right (sqrt_nonneg _) (abs_sin_le_one _)
  · rw [abs_neg,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_of_le_one_right (sqrt_nonneg _) (abs_cos_le_one _)

def transversal (x:V):V →L[ℝ] ℝ := speed k ⟪D.mom k,x⟫ • innerSL ℝ (D.mom k)

theorem wave_fder (x:V):HasFDerivAt (fun y:V=>wave k ⟪D.mom k,y⟫) (transversal D k x) x:=
  (wave_der k _).comp_hasFDerivAt x (innerSL ℝ (D.mom k)).hasFDerivAt

theorem transversal_le (x:V):‖transversal D k x‖≤√2*‖D.mom k‖:=by
  rw [transversal,norm_smul,Real.norm_eq_abs,innerSL_apply_norm]
  exact mul_le_mul_of_nonneg_right (speed_le _ _) (norm_nonneg _)


end UV.CriticalWilson
