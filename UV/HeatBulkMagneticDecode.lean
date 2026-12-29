import UV.HeatBulkMagneticRaw

/-! Off the static mode the nonnegative extended integral equals the continuous ordinary response. Finiteness of the time reading implies integrability. -/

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
open UV.MagneticObstruction
variable {ρ:Measure ℝ}

namespace Candidate
variable (c:Candidate ρ) {u}
include c
theorem nonneg {x:ℝ} (p:0≤x):0≤response ρ x:=by
  apply integral_nonneg_of_ae
  filter_upwards [c.support] with s h
  exact inv_nonneg.mpr (add_nonneg p h)

theorem finite_read {x:ℝ} (p:0<x):transform ρ x=ENNReal.ofReal (response ρ x):=by
  apply (ofReal_integral_eq_lintegral_ofReal (c.test x p) _).symm
  filter_upwards [c.support] with s h
  exact inv_nonneg.mpr (add_nonneg p.le h)

theorem trace_ct (a:Away u):Continuous (traceAt u (fun q=>response ρ (q^2))):=by
  apply continuous_iff_continuousAt.mpr
  intro q
  by_cases z:q=0
  · subst q
    refine (continuousAt_const (y:=(0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [a] with x h
    simp [traceAt,h]
  exact (continuousAt_const.mul (u.smooth.continuous.continuousAt.pow 2)).mul
    ((c.continuous (sq_pos_of_ne_zero z)).comp (f:=fun y:ℝ=>y^2) (continuousAt_id.pow 2))

theorem decode (a:Away u) {b:ℝ} (h:0≤b)
    (r:(∫⁻ q,probe ρ u q)=ENNReal.ofReal b):
    Integrable (traceAt u (fun q=>response ρ (q^2))) ∧
    (∫ q,traceAt u (fun q=>response ρ (q^2)) q)=b:=by
  let f:=traceAt u (fun q=>response ρ (q^2))
  have m:AEStronglyMeasurable f volume:=(c.trace_ct a).aestronglyMeasurable
  have p:0≤ᵐ[volume] f:=ae_of_all _ fun q=>mul_nonneg (mul_nonneg time_pos.le
    (sq_nonneg _)) (c.nonneg (sq_nonneg q))
  have d:(∫⁻ q,ENNReal.ofReal (f q))=ENNReal.ofReal b:=by
    refine (lintegral_congr_ae ?_).trans r
    filter_upwards [(Set.countable_singleton (0:ℝ)).ae_notMem volume] with q l
    simp only [f,traceAt,probe,c.finite_read (sq_pos_of_ne_zero (show q≠0 from l)),
      ENNReal.ofReal_mul (mul_nonneg time_pos.le (sq_nonneg _))]
  exact ⟨⟨m,(hasFiniteIntegral_iff_ofReal p).2 (d.trans_lt ENNReal.ofReal_lt_top)⟩,by
    rw [integral_eq_lintegral_of_nonneg_ae p m,d,ENNReal.toReal_ofReal h]⟩
end Candidate

end Magnetic
end Volume
end UV.HeatBulk
