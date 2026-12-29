import UV.HeatBulkMagneticAnnulus
import UV.HeatBulkMagneticSmeared

/-! The normalized magnetic weight has finite first radial moment, which lies in the same thin squared-radius interval as the spatial packet. -/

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
open Detector PhotonLimit
open scoped Classical
open Fourier Testing
namespace Magnetic
open scoped FourierTransform
set_option synthInstance.maxHeartbeats 160000
variable (q:ℝ) (k:S) (p:V)
variable {M:Model} {K:V→V→V→ℝ} (H:M.Spectrum K)
variable (u:Window ℝ) (g:Window S)
namespace Annulus
variable (A:Annulus M)

def moment:=∫ k,‖k‖^2*A.g.weight k

theorem weighted_int:Integrable (fun k=>‖k‖^2*A.g.weight k):=
  (show Continuous (fun k=>‖k‖^2*A.g.weight k) from
    (continuous_norm.pow 2).mul A.g.w_ct).integrable_of_hasCompactSupport A.g.w_cpt.mul_left

theorem zero (z:A.g.val k=0):A.g.vector k=0:=by simp [Window.vector,z]
theorem empty (z:A.g.val k=0):A.g.weight k=0:=by simp [Window.weight,A.zero k z]
theorem weights:A.b*A.g.weight k≤‖k‖^2*A.g.weight k ∧
    ‖k‖^2*A.g.weight k≤(A.b+A.ε)*A.g.weight k:=by
  by_cases e:A.g.val k=0
  · simp [A.empty k e]
  obtain ⟨h,l⟩:=A.localize k e
  exact ⟨mul_le_mul_of_nonneg_right h.le (A.g.w_nn k),mul_le_mul_of_nonneg_right l.le (A.g.w_nn k)⟩

theorem moment_bounds:A.b≤A.moment ∧ A.moment≤A.b+A.ε:=by
  have a:=integral_mono (A.g.w_int.const_mul _) A.weighted_int (fun k=>(A.weights k).1)
  have b:=integral_mono A.weighted_int (A.g.w_int.const_mul _) (fun k=>(A.weights k).2)
  rw [integral_const_mul,A.normalized,mul_one] at a b
  exact ⟨a,b⟩
end Annulus

end Magnetic
end Volume
end UV.HeatBulk
