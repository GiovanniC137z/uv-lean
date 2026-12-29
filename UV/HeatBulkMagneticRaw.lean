import UV.HeatBulkMagneticPositive
import UV.HeatBulkMagneticLocalization

/-! Use a positive, extended-valued transform before proving finiteness. No convention for divergent real Bochner integrals can produce a spurious representation. -/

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

def transform (ρ:Measure ℝ) (x:ℝ):ℝ≥0∞:=∫⁻ s,ENNReal.ofReal ((x+s)⁻¹) ∂ρ
def probe (ρ:Measure ℝ) (u:Window ℝ) (q:ℝ):ℝ≥0∞:=
  ENNReal.ofReal (timeFactor*u.val q^2)*transform ρ (q^2)

theorem from_one (l:∀ᵐ s ∂ρ,0≤s) {x:ℝ} (p:0<x) (h:transform ρ x≠⊤):Candidate ρ:=by
  have r:0≤ᵐ[ρ] (fun s=>(x+s)⁻¹):=by
    filter_upwards [l] with s b
    exact inv_nonneg.mpr (add_nonneg p.le b)
  exact ⟨l,x,p,(measurable_const.add measurable_id).inv.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal r).2 (lt_top_iff_ne_top.2 h)⟩

variable {u}
theorem from_window (l:∀ᵐ s ∂ρ,0≤s) (t:0<u.val 1)
    (h:(∫⁻ q,probe ρ u q)≠⊤):Candidate ρ:=by
  let U:=Function.support u.val ∩ Ioi 0
  have m:IsOpen U:=u.smooth.continuous.isOpen_support.inter isOpen_Ioi
  have z:=m.measure_pos volume ⟨1,t.ne',mem_Ioi.mpr (zero_lt_one (α:=ℝ))⟩
  by_contra b
  have e:(∫⁻ _ in U,(⊤:ℝ≥0∞))≤∫⁻ q in U,probe ρ u q:=by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem m.measurableSet] with q v
    have r:0<q^2:=pow_pos (show 0<q from v.2) _
    have d:transform ρ (q^2)=⊤:=by_contra fun y=>b (from_one l r y)
    rw [probe,d,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (mul_pos time_pos
      (sq_pos_of_ne_zero v.1))).ne']
  rw [setLIntegral_const,ENNReal.top_mul z.ne'] at e
  exact h (top_unique (e.trans (setLIntegral_le_lintegral U _)))

end Magnetic
end Volume
end UV.HeatBulk
