import UV.HeatBulkMagneticReflected

/-! Second moment of a pair of actual smooth curl tests. Spatial integration gives the same density as the Stieltjes obstruction. -/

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
open TimeTest
variable {D:Law} (Y:State D Tests) (n:ℕ) (s t:ℝ)

def reading (g:Window S) (Y:State D Tests) (n:ℕ) (s t:ℝ):=
  ∫ x,Y.z x (field g n (-s))*Y.z x (field g n t) ∂D.μ

def responseAt (K:V→V→V→ℝ) (n:ℕ) (t q:ℝ):=
  mode n q^2*(A.density K q*cos (q*t))

theorem reading_value (h:M.Describes Y K):
    reading A.g Y n s t=∫ q,A.responseAt K n (s+t) q:=by
  let L:=field A.g n (-s)
  let R:=field A.g n t
  obtain ⟨_,i,d⟩:=h.covariance L R
  have z:Integrable (fun r:Event=>Model.spectral K L R (join r.1 r.2)) (volume.prod volume):=
    split_volume.symm.integrable_comp_of_integrable i
  rw [reading]
  refine d.trans ?_
  rw [←split_volume.symm.integral_comp split.symm.measurableEmbedding]
  refine (integral_prod _ z).trans ?_
  apply integral_congr_ae
  filter_upwards with q
  simp only [L,R,reflected _ _ h.matrix,integral_const_mul,responseAt,density,signal]
  ring

theorem reading_limit (h:M.Describes Y K):
    Tendsto (fun n=>reading A.g Y n s t) atTop (𝓝 (A.lag K (s+t))):=by
  simp only [A.reading_value Y _ _ _ h]
  refine tendsto_integral_of_dominated_convergence (fun q=>‖A.density K q‖) ?_
    (A.density_int h.matrix).norm ?_ ?_
  · intro j
    have m:=line_ct ((pulse j).integrable (μ:=volume))
    exact (m.aestronglyMeasurable.pow 2).mul (line_int (A.density_int h.matrix) _).aestronglyMeasurable
  · intro j
    filter_upwards with q
    rw [responseAt,norm_mul,norm_pow,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg _)
      (mode_bound q j))).trans (line_bound _ _)
  filter_upwards with q
  simpa only [one_pow,one_mul] using ((mode_limit q).pow 2).mul_const
    (A.density K q*cos (q*(s+t)))
end Annulus

end Magnetic
end Volume
end UV.HeatBulk
