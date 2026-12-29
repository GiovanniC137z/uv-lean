import UV.HeatBulkMagneticRealTime

/-! The bounded continuous covariance at time separation t has positive equal-time value. Its pairings against every real time window recover exactly the second moments of the original field. -/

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

def lag (K:V→V→V→ℝ):=cosineLine (A.density K)
include H in
theorem lag_ct:Continuous (A.lag K):=line_ct (A.density_int H)
include H in
theorem lag_pos:0<A.lag K 0:=by
  simpa only [lag,cosineLine,mul_zero,Real.cos_zero,mul_one] using A.equal_time H
include H in
theorem lag_bdd:∃ C,∀ t:ℝ,0≤t→|A.lag K t|≤C:=
  ⟨_,fun t _=>line_bdd (A.density_int H) t⟩
theorem lag_even (t:ℝ):A.lag K (-t)=A.lag K t:=by
  simp only [lag,cosineLine,mul_neg,Real.cos_neg]

variable {D:Law} {Y:State D Tests}
theorem lag_measurement (h:M.Describes Y K):
    measured Y u A.g=∫ t,u.paired.pulse t*A.lag K t:=by
  rw [(measurement u A.g h).2,lag,line_swap u.paired.pulse.integrable (A.density_int h.matrix)]
  refine integral_congr_ae (ae_of_all _ fun q=>?_)
  simp only [traceAt,Window.cosine_forward,density,Window.paired]
  ring
end Annulus

end Magnetic
end Volume
end UV.HeatBulk
