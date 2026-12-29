import UV.HeatBulkMagneticRealTime

/-! The cosine transform of a single decaying carrier excitation has the required factor of two. Its static specialization drops out on windows vanishing near zero. -/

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

def decayAt (E t:ℝ):=exp (-E*|t|)
def singleWeight (u:Window ℝ) (E q:ℝ):=u.windowWeight q*(2*E/(q^2+E^2))
variable {E:ℝ}
theorem decay_int (e:0<E):Integrable (decayAt E):=by
  have h:(∫ t,decayAt E t)=2/E:=by
    unfold decayAt
    rw [integral_comp_abs (f:=fun t=>exp (-E*t)),integral_exp_mul_Ioi
      (neg_lt_zero.mpr e) 0]
    simp [div_eq_mul_inv]
  exact Integrable.of_integral_ne_zero (h.trans_ne (by positivity))

theorem one_decay (e:0<E):cosineLine (decayAt E) q=2*E/(q^2+E^2):=by
  have z (t:ℝ):decayAt E t*cos (t*q)=cos (q*|t|)*exp (-|t| *E):=by
    rw [decayAt,mul_comm t q,mul_comm,show -E*|t|= -|t| *E by ring]
    rcases le_total 0 t with l|l
    · rw [abs_of_nonneg l]
    rw [abs_of_nonpos l,mul_neg,Real.cos_neg]
  simp only [cosineLine,z]
  rw [integral_comp_abs (f:=fun t=>cos (q*t)*exp (-t*E)),RadialLight.Transfer.cosine e]
  ring

theorem one_rate (a:Away u) (e:0≤E):
    (∫ t,u.paired.pulse t*decayAt E t)=∫ q,singleWeight u E q:=by
  rcases e.eq_or_lt with rfl|p
  · have z:=Window.cosine_forward 0 u.paired
    simpa [cosineLine,decayAt,singleWeight,Window.paired,a.self_of_nhds] using z
  simp_rw [←u.cosine_inverse,mul_comm (cosineLine u.windowWeight _)]
  rw [line_swap (decay_int p) u.weight_integrable]
  simp only [one_decay _ p,singleWeight]

end Magnetic
end Volume
end UV.HeatBulk
