import UV.HeatBulkRealization
import UV.HeatBulkQuarter

/-! The true dimensionless covariance block at one signed mode, tested on arbitrary ambient vectors. Projection occurs before the photon is measured. -/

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
namespace Model
variable (M:Model) (B:Box)
open Fourier
variable (k:MeanZeroMode) (v w:V)
set_option synthInstance.maxHeartbeats 150000

def channel (k:MeanZeroMode):V→ₗ[ℝ](M.law B).H:=
  (readingMode B.pos B.big M.ha M.m M.e k).comp (transverse k).toLinearMap
def gram (k:MeanZeroMode) (v w:V):=⟪M.channel B k v,M.channel B k w⟫

theorem gram_symm:M.gram B k v w=M.gram B k w v:=real_inner_comm _ _
theorem gram_self:M.gram B k v v=‖M.channel B k v‖^2:=real_inner_self_eq_norm_sq _
theorem gram_even:M.gram B (mate k) v w=M.gram B k v w:=by
  simp only [gram,channel,Action.same_transverse]
  exact Action.even (m:=M.m) B.pos B.big M.ha M.e k (transverse k v) (transverse k w)
theorem channel_norm:‖M.channel B k v‖≤slope M.δ*‖v‖:=by
  have b:=(M.cmp B).le M.small (wire k (transverse k v))
  rw [wire_norm] at b
  exact b.trans (mul_le_mul_of_nonneg_left (norm_transverse k v) (slope_pos M.small).le)
theorem gram_abs:|M.gram B k v w|≤slope M.δ*‖v‖*(slope M.δ*‖w‖):=
  (abs_real_inner_le_norm _ _).trans
    (mul_le_mul (M.channel_norm B k v) (M.channel_norm B k w) (norm_nonneg _)
      (mul_nonneg (slope_pos M.small).le (norm_nonneg _)))

theorem gram_bounds:
    ‖transverse k v‖^2/(1+δmode M.a B.R M.hm M.e k)≤M.gram B k v v ∧
    M.gram B k v v≤‖transverse k v‖^2/(1-δmode M.a B.R M.hm M.e k):=by
  rw [gram_self]
  exact wire_comparison B.pos B.big M.ha M.hm M.e k _ M.small

end Model
end Volume
end UV.HeatBulk
