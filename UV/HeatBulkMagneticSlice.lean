import UV.HeatBulkMagneticMoment
import UV.HeatBulkMagneticRelative
import UV.HeatBulkMagneticLeak

/-! Slice estimates for the actual transverse magnetic kernel. The bound is integrable on space for each good nonzero carrier frequency. -/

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

variable {q k}
theorem relative (b:M.Bounds (join q k) (K (join q k))):
    |kernel K A.g q k-baseline A.g q k|≤decay M (q^2)*baseline A.g q k:=
  (kernel_bounds q k A.g b).2.trans (mul_le_mul_of_nonneg_right (fee_less q k M)
    (div_nonneg (A.g.w_nn k) (by positivity)))

theorem control (r:0<q^2) (b:M.Bounds (join q k) (K (join q k))):
    ‖kernel K A.g q k‖≤(1+decay M (q^2))*(A.g.weight k/q^2):=by
  have u:=A.relative b
  rw [Real.norm_of_nonneg (kernel_bounds q k A.g b).1]
  refine le_trans (b:= (1+decay M (q^2))*baseline A.g q k) ?_
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (A.g.w_nn k) r
      (le_add_of_nonneg_right (sq_nonneg _))) (add_nonneg zero_le_one (decay_nonneg M _)))
  linarith [(abs_le.mp u).2]

include H in
theorem slice_int (r:0<q^2) (l:Regular M K q):Integrable (kernel K A.g q):=by
  refine ((A.g.w_int.div_const (q^2)).const_mul (1+decay M (q^2))).mono'
    (kernel_m q H A.g).aestronglyMeasurable ?_
  exact l.mono fun _ b=>A.control r b
end Annulus

end Magnetic
end Volume
end UV.HeatBulk
