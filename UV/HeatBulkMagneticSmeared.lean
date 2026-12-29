import UV.HeatBulkMagneticObservable

/-! Every temporal window probes the scalar multiplier obtained by spatially smearing the same exact field. The carrier sign drops out by simultaneous inversion of all wave numbers. -/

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

include H in
theorem even_signal:signal K g (-q)=signal K g q:=by
  rw [signal,←integral_neg_eq_self _ volume,signal]
  apply integral_congr_ae
  filter_upwards with k
  rw [kernel,kernel,reverse,H.even,g.vector_odd]
  have a:=diagonal (H.linear (join q k)) (g.vector k) (-1)
  simp only [neg_one_smul,neg_sq,one_pow,one_mul] at a
  rw [a]

include H in
theorem squared:frequency K g (q^2)=signal K g q:=by
  rw [frequency,sqrt_sq_eq_abs]
  rcases le_total 0 q with e|e
  · rw [abs_of_nonneg e]
  rw [abs_of_nonpos e,even_signal q H]

variable {D:Law} {Y:State D Tests}
def measured (Y:State D Tests) (u:Window ℝ) (g:Window S):=
  ∫ x,Y.z x (detector u g)^2 ∂D.μ
theorem measurement (h:M.Describes Y K):
    Integrable (traceAt u (signal K g)) ∧
    measured Y u g=∫ q,traceAt u (signal K g) q:=by
  let F:=detector u g
  obtain ⟨_,i,d⟩:=h.covariance F F
  have z:Integrable (fun r:Event=>Model.spectral K F F (join r.1 r.2)) (volume.prod volume):=
    split_volume.symm.integrable_comp_of_integrable i
  have l (q:ℝ):(∫ k,Model.spectral K F F (join q k))=traceAt u (signal K g) q:=by
    simp only [F,on_slice _ _ h.matrix,integral_const_mul,signal,traceAt]
  constructor
  · exact z.integral_prod_left.congr (ae_of_all _ l)
  rw [measured]
  simp only [sq]
  refine d.trans ?_
  rw [←split_volume.symm.integral_comp split.symm.measurableEmbedding]
  exact (integral_prod _ z).trans (integral_congr_ae (ae_of_all _ l))

end Magnetic
end Volume
end UV.HeatBulk
