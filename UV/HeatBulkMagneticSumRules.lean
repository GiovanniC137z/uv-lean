import UV.HeatBulkMagneticMonotone

/-! The two tail coefficients force unit total spectral weight and the actual finite first moment, even when neither one was assumed. -/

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
variable (c:Candidate ρ)
include c
theorem scaled_integral {y:ℝ} (p:0<y):
    Integrable (scaled y) ρ ∧ (∫ s,scaled y s ∂ρ)=normalized ρ y:=by
  exact ⟨(c.test y p).const_mul _,by unfold scaled normalized response;rw [integral_const_mul]⟩

theorem probability (t:Tendsto (normalized ρ) atTop (𝓝 1)):
    IsProbabilityMeasure ρ:=by
  obtain ⟨i,h⟩:=c.recover (F:=fun _=>1) (ae_of_all ρ fun _=>zero_le_one) measurable_const
    (B:=1) zero_le_one (by
      intro n
      simp only [one_mul]
      exact (c.scaled_integral (stage_pos n)).1) (by
      refine (t.comp stage_top).congr' (.of_forall fun n=>?_)
      simp only [Function.comp_apply,one_mul,(c.scaled_integral (stage_pos n)).2])
  letI:IsFiniteMeasure ρ:=(integrable_const_iff_isFiniteMeasure one_ne_zero).mp i
  rw [integral_const,smul_eq_mul,mul_one,measureReal_def] at h
  refine ⟨?_⟩
  rw [←ENNReal.ofReal_toReal (measure_ne_top ρ univ),h,ENNReal.ofReal_one]

theorem weighted_integral [IsProbabilityMeasure ρ] {y:ℝ} (p:0<y):
    Integrable (fun s=>s*scaled y s) ρ ∧ (∫ s,s*scaled y s ∂ρ)=defect ρ y:=by
  have r:(fun s=>s*scaled y s)=ᵐ[ρ] (fun s=>y*(1-scaled y s)):=by
    filter_upwards [c.support] with s h
    simp only [scaled]
    field_simp
    ring
  obtain ⟨a,b⟩:=c.scaled_integral p
  have i:Integrable (fun _:ℝ=>(1:ℝ)) ρ:=integrable_const _
  refine ⟨((i.sub a).const_mul _).congr r.symm,?_⟩
  rw [integral_congr_ae r,integral_const_mul,integral_sub i a,b,integral_const,
    measureReal_univ_eq_one,one_smul,defect]

theorem sum_rules {B:ℝ} (p:0≤B)
    (t:Tendsto (normalized ρ) atTop (𝓝 1)) (d:Tendsto (defect ρ) atTop (𝓝 B)):
    IsProbabilityMeasure ρ ∧ Integrable (fun s=>s) ρ ∧ (∫ s,s ∂ρ)=B:=by
  letI:=c.probability t
  refine ⟨this,c.recover c.support measurable_id p
    (fun n=>(c.weighted_integral (stage_pos n)).1) ?_⟩
  exact (d.comp stage_top).congr' (.of_forall fun n=>(c.weighted_integral (stage_pos n)).2.symm)
end Candidate

end Magnetic
end Volume
end UV.HeatBulk
