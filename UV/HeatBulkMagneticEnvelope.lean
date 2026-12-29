import UV.HeatBulkMagneticUpper
import UV.HeatBulkMagneticTail
import UV.HeatBulkMagneticBarrier
import UV.HeatBulkMagneticPositive

/-! Both sides of the tail estimate are continuous envelopes. Matching the smeared readings forces those bounds at every positive squared frequency. -/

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

def envelope (s x:ℝ):=(x-A.moment+s*A.error x)/x^2

theorem smooth_at (s:ℝ) {x:ℝ} (p:0<x):ContinuousAt (A.envelope s) x:=by
  unfold envelope error decay
  have l:=p.ne'
  fun_prop (disch:=positivity)

variable {q}
include H in
theorem envelope_at (p:0<q^2) (r:Regular M K q):
    A.envelope (-1) (q^2)≤signal K A.g q ∧ signal K A.g q≤A.envelope 1 (q^2):=by
  have h:=abs_le.mp (A.high H p r)
  unfold envelope
  rw [div_le_iff₀ (pow_pos p 2),le_div_iff₀ (pow_pos p 2)]
  constructor <;> linarith only [h.1,h.2]

include H in
theorem tail_transfer (c:Candidate ρ) (d:Matches (signal K A.g) (response ρ))
    {x:ℝ} (p:0<x):|x^2*response ρ x-x+A.moment|≤A.error x:=by
  have a:=d.barrier (regular H) p (c.continuous p) (A.smooth_at 1 p)
    ((lt_mem_nhds p).mono fun _ h q e r=>by
      subst_vars
      exact (A.envelope_at H h r).2)
  have b:=d.neg.barrier (regular H) p (c.continuous p).neg (A.smooth_at (-1) p).neg
    ((lt_mem_nhds p).mono fun _ h q e r=>by
      subst_vars
      exact neg_le_neg (A.envelope_at H h r).1)
  simp only [neg_le_neg_iff] at b
  unfold envelope at a b
  rw [le_div_iff₀ (pow_pos p 2)] at a
  rw [div_le_iff₀ (pow_pos p 2)] at b
  rw [abs_le]
  constructor <;> linarith only [a,b]
end Annulus

end Magnetic
end Volume
end UV.HeatBulk
