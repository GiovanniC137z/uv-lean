import UV.HeatBulkMagneticSmeared
import UV.ZeroMagneticObstruction

/-! A candidate transfer measure may have infinite total mass. Finiteness of one positive-frequency reading suffices to control its Stieltjes transform locally everywhere off the origin. -/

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

structure Candidate (ρ:Measure ℝ):Prop where
  support:∀ᵐ s ∂ρ,0≤s
  finite:∃ a:ℝ,0<a ∧ Integrable (fun s=>(a+s)⁻¹) ρ

namespace Candidate
variable (c:Candidate ρ)
include c
theorem test (x:ℝ) (h:0<x):Integrable (fun s=>(x+s)⁻¹) ρ:=by
  obtain ⟨a,p,i⟩:=c.finite
  apply (i.const_mul (1+a/x)).mono' ((measurable_const.add measurable_id).inv.aestronglyMeasurable)
  filter_upwards [c.support] with s b
  rw [id_eq,Real.norm_of_nonneg (by positivity:(0:ℝ)≤(x+s)⁻¹)]
  field_simp
  nlinarith [mul_nonneg p.le h.le,mul_nonneg p.le b]

theorem continuous {x:ℝ} (p:0<x):ContinuousAt (response ρ) x:=by
  have t:0<x/2:=half_pos p
  apply tendsto_integral_filter_of_dominated_convergence (fun s=>(x/2+s)⁻¹)
    (.of_forall fun y=>(measurable_const.add measurable_id).inv.aestronglyMeasurable) _ (c.test _ t)
  · filter_upwards [c.support] with s b
    exact (tendsto_id.add_const s).inv₀ (by positivity)
  filter_upwards [lt_mem_nhds (half_lt_self p)] with y a
  filter_upwards [c.support] with s b
  have :0<y:=t.trans a
  rw [id_eq,Real.norm_of_nonneg (by positivity:(0:ℝ)≤(y+s)⁻¹)]
  exact inv_anti₀ (by positivity) (add_le_add a.le le_rfl)
end Candidate

end Magnetic
end Volume
end UV.HeatBulk
