import UV.HeatBulkMagneticSignal

/-! The continuous inverse carrier covariance is obtained by integrating the actual density. The real cosine transform pairs any two integrable amplitudes with absolute Fubini control. -/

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

def cosineLine (f:ℝ→ℝ) (t:ℝ):=∫ q,f q*cos (q*t)

variable {f h:ℝ→ℝ}
theorem line_bound (t:ℝ) (q:ℝ):‖f q*cos (q*t)‖≤‖f q‖:=by
  rw [norm_mul,Real.norm_eq_abs (cos _)]
  exact mul_le_of_le_one_right (norm_nonneg _) (abs_cos_le_one _)

theorem line_int (i:Integrable f) (t:ℝ):Integrable (fun q=>f q*cos (q*t)):=
  i.norm.mono' (i.aestronglyMeasurable.mul (by fun_prop)) (ae_of_all _ (line_bound t))

theorem line_ct (i:Integrable f):Continuous (cosineLine f):=by
  exact continuous_of_dominated (fun t=>(line_int i t).aestronglyMeasurable)
    (fun t=>ae_of_all _ (line_bound t)) i.norm (ae_of_all _ fun _=>by fun_prop)

theorem line_bdd (i:Integrable f) (t:ℝ):|cosineLine f t|≤∫ q,‖f q‖:=
  (abs_integral_le_integral_abs (f:=fun q=>f q*cos (q*t))).trans
    (integral_mono (line_int i t).abs i.norm (fun q=>line_bound t q))

theorem line_swap (i:Integrable f) (j:Integrable h):
    (∫ t,f t * cosineLine h t)=∫ q,h q * cosineLine f q:=by
  let r:=fun (t q:ℝ)=>f t*h q*cos (q*t)
  have l:Integrable (Function.uncurry r) (volume.prod volume):=by
    refine (i.norm.mul_prod j.norm).mono'
      ((i.mul_prod j).aestronglyMeasurable.mul (by fun_prop)) ?_
    filter_upwards with x
    change ‖f x.1*h x.2*cos (x.2*x.1)‖≤‖f x.1‖*‖h x.2‖
    rw [norm_mul,norm_mul,Real.norm_eq_abs (cos _)]
    exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)
  have a (t:ℝ):f t * cosineLine h t=∫ q,r t q:=by simp only [cosineLine,r,mul_assoc,integral_const_mul]
  simp_rw [a]
  rw [integral_integral_swap l]
  apply integral_congr_ae
  filter_upwards with q
  rw [cosineLine,←integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun t=>by simp only [r,mul_comm q t];ring)

end Magnetic
end Volume
end UV.HeatBulk
