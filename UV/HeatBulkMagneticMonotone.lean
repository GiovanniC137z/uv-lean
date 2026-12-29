import UV.HeatBulkMagneticPositive

/-! Monotone recovery of a nonnegative spectral moment from spectral readings. Integrability of the mark is a conclusion. -/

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

def stage (n:ℕ):ℝ:=(n:ℝ)+1
theorem stage_pos (n:ℕ):0<stage n:=by unfold stage;positivity
theorem stage_top:Tendsto stage atTop atTop:=
  tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
theorem rises {s:ℝ} (p:0≤s):Monotone (fun n=>scaled (stage n) s):=by
  intro i j h
  have u:=stage_pos i
  have v:=stage_pos j
  have l:stage i≤stage j:=add_le_add (Nat.cast_le.mpr h) le_rfl
  simp only [scaled,←div_eq_mul_inv]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right l p]

theorem saturates {s:ℝ} (p:0≤s):
    Tendsto (fun n=>scaled (stage n) s) atTop (𝓝 1):=by
  have l:=tendsto_atTop_add_const_right _ s stage_top
  have t:=(tendsto_const_nhds (x:=(1:ℝ))).sub (l.const_div_atTop s)
  rw [sub_zero] at t
  exact t.congr' (.of_forall fun n=>by
    have h:=stage_pos n
    simp only [scaled]
    field_simp
    ring)

theorem recover (c:Candidate ρ) {F:ℝ→ℝ} (p:∀ᵐ s ∂ρ,0≤F s)
    (m:Measurable F) {B:ℝ} (b:0≤B)
    (i:∀ n,Integrable (fun s=>F s*scaled (stage n) s) ρ)
    (t:Tendsto (fun n=>∫ s,F s*scaled (stage n) s ∂ρ) atTop (𝓝 B)):
    Integrable F ρ ∧ (∫ s,F s ∂ρ)=B:=by
  let f:=fun (n:ℕ) (s:ℝ)=>F s*scaled (stage n) s
  have d:Tendsto (fun n=>∫⁻ s,ENNReal.ofReal (f n s) ∂ρ) atTop
      (𝓝 (∫⁻ s,ENNReal.ofReal (F s) ∂ρ)):=by
    apply lintegral_tendsto_of_tendsto_of_monotone
    · exact fun n=>(i n).aemeasurable.ennreal_ofReal
    · filter_upwards [c.support,p] with s h l
      exact fun _ _ r=>ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (rises h r) l)
    filter_upwards [c.support] with s h
    exact ENNReal.tendsto_ofReal (by simpa only [mul_one] using (saturates h).const_mul (F s))
  have r:(∫⁻ s,ENNReal.ofReal (F s) ∂ρ)=ENNReal.ofReal B:=by
    apply tendsto_nhds_unique d
    refine (ENNReal.tendsto_ofReal t).congr' (.of_forall fun n=>?_)
    apply ofReal_integral_eq_lintegral_ofReal (i n)
    filter_upwards [c.support,p] with s a l
    have h:=stage_pos n
    exact mul_nonneg l (by unfold scaled;positivity)
  exact ⟨⟨m.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal p).2
    (r.trans_lt ENNReal.ofReal_lt_top)⟩,by
      rw [integral_eq_lintegral_of_nonneg_ae p m.aestronglyMeasurable,r,ENNReal.toReal_ofReal b]⟩
end Candidate

end Magnetic
end Volume
end UV.HeatBulk
