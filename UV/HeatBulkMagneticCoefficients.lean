import UV.HeatBulkMagneticEnvelope

/-! The weak high-frequency test determines the two normalized limits. A continuous spectral response would also have to obey the strict soft inequality on an entire positive interval. -/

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
open UV.MagneticObstruction
variable {ρ:Measure ℝ}

include H
variable (c:Candidate ρ) (d:Matches (signal K A.g) (response ρ))
include c d

theorem coefficients:
    Tendsto (UV.MagneticObstruction.normalized ρ) atTop (𝓝 1) ∧ Tendsto (defect ρ) atTop (𝓝 A.moment):=by
  have h:Tendsto (defect ρ) atTop (𝓝 A.moment):=by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (.of_forall fun _=>dist_nonneg) ?_ A.error_limit
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x p
    rw [Real.dist_eq,show defect ρ x-A.moment= -(x^2*response ρ x-x+A.moment) by
      unfold defect UV.MagneticObstruction.normalized;ring,abs_neg]
    exact A.tail_transfer H c d p
  refine ⟨?_,h⟩
  have l:=(tendsto_const_nhds (x:=(1:ℝ))).sub (h.mul (tendsto_inv_atTop_zero (𝕜:=ℝ)))
  rw [mul_zero,sub_zero] at l
  refine l.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x p
  simp only [defect]
  field_simp
  ring

theorem cap_transfer {x:ℝ} (p:0<x) (r:x<A.b):response ρ x≤A.cap x:=by
  have u:ContinuousAt A.cap x:=continuousAt_const.div (continuousAt_id.add_const _)
    (add_pos p A.pos).ne'
  refine d.barrier (regular H) p (c.continuous p) u ?_
  filter_upwards [lt_mem_nhds p,gt_mem_nhds r] with y a b
  intro q e l
  subst y
  exact A.soft H a b l
end Annulus

end Magnetic
end Volume
end UV.HeatBulk
