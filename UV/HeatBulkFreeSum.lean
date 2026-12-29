import UV.HeatBulkFreeSpectrum

/-! The two physical Fourier phases together give the exact proxy. The proof sums the infinite lattice before bounding the volume-independent seminorm. -/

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
open scoped Classical
namespace Fourier
open Detector Model.Run
variable (B:Box) (F:Tests) (k:MeanZeroMode) (p:V) (r:ℝ)
set_option synthInstance.maxHeartbeats 145000

theorem uniform_proxy: Summable (summandFree B F) ∧ proxy B F≤total*fee F^2:=by
  let g:=fun k=>(vol B.pos)⁻¹*summandFree B F k
  have r (s:Finset MeanZeroMode):∑ k∈s,g k≤total*fee F^2:=by
    refine (Finset.sum_le_sum (fun k _=>free_le B F k)).trans ?_
    rw [←Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (walls B.pos B.big s) (sq_nonneg _)
  have q:Summable g:=summable_of_sum_le
    (fun i=>mul_nonneg (inv_pos.mpr (vol_pos B.pos)).le (weight_nn B F i)) r
  have u:Summable (summandFree B F):=by
    simpa only [g,mul_inv_cancel_left₀ (vol_pos B.pos).ne'] using q.mul_left (vol B.pos)
  exact ⟨u,le_of_tendsto' (u.hasSum.mul_left _) r⟩

def bare (B:Box) (F:Tests) (k:MeanZeroMode):=
  (Detector.base B.pos k*√2)^2*‖amplitude F (momentum B.R k) (angle k)‖^2

theorem paired_free:bare B F k+bare B F (mate k)=
    2*((vol B.pos)⁻¹*summandFree B F k):=by
  have h:Detector.mass B.pos^2=(vol B.pos)⁻¹:=by rw [Detector.mass,inv_pow,Real.sq_sqrt (vol_pos B.pos).le]
  simp only [bare,Detector.base,mul_pow,h,inv_pow,Real.sq_sqrt (by norm_num:0≤(2:ℝ)),
    Action.momentum_anti,norm_neg,summandFree,modulusSq,forward_angle,
    show angle k=(if Action.forward k then 0 else π/2) from rfl]
  split <;> simp only [amp_even,amp_odd,norm_neg] <;> ring
theorem le_bare:
    ‖slotsAt B F k‖^2≤bare B F k:=by
  rw [slotsAt,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_transverse k _) 2) (sq_nonneg _)

end Fourier
end Volume
end UV.HeatBulk
