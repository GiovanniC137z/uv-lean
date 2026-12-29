import UV.HeatBulkAmplitudeBound
import UV.HeatBulkReflected

/-! The proxy uses the full unsmoothed modulus squared of the Fourier transform. Its inverse-square lattice sum is finite uniformly in the period after division by the volume. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Periodic Harmonics Source
open scoped ContDiff
namespace Volume
open scoped Classical
namespace Fourier
open Detector Model.Run
variable (B:Box) (F:Tests) (k:MeanZeroMode) (p:V) (r:ℝ)
set_option synthInstance.maxHeartbeats 145000

def modulusSq (F:Tests) (p:V):=‖amplitude F p 0‖^2+‖amplitude F p (π/2)‖^2
def summandFree (B:Box) (F:Tests) (k:MeanZeroMode):=
  modulusSq F (momentum B.R k)*(‖momentum B.R k‖^2)⁻¹
def proxy (B:Box) (F:Tests):=(vol B.pos)⁻¹*(∑' k,summandFree B F k)
theorem weight_nn:0≤summandFree B F k:=by unfold summandFree modulusSq;positivity

theorem free_le: (vol B.pos)⁻¹*summandFree B F k≤wall B.pos k^2 * fee F^2:=by
  let q:=momentum B.R k
  have y:modulusSq F q≤2*(Lattice.smooth q*fee F)^2:=
    (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (amp_le F q 0) 2)
       (pow_le_pow_left₀ (norm_nonneg _) (amp_le F q (π/2)) 2)).trans_eq (two_mul _).symm
  have r:(vol B.pos)⁻¹=Detector.mass B.pos^2:=by
    rw [Detector.mass,inv_pow,Real.sq_sqrt (vol_pos B.pos).le]
  rw [summandFree,r,wall,Detector.factor,Detector.base]
  change Detector.mass B.pos^2*(modulusSq F q*(‖q‖^2)⁻¹)≤
    (Detector.mass B.pos*‖q‖⁻¹*Lattice.smooth q*√2*(1+‖q‖))^2*fee F^2
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right y (by positivity)) (sq_nonneg _)).trans ?_
  rw [mul_pow _ (1+‖q‖),mul_pow _ (√2),Real.sq_sqrt (by norm_num)]
  have t:=one_le_pow₀ (show 1≤1+‖q‖ by simp) (n:=2)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left t (by positivity)) (sq_nonneg _))
  simp only [mul_pow,inv_pow]
  ring

end Fourier
end Volume
end UV.HeatBulk
