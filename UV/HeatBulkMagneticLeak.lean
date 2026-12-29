import UV.HeatBulkMagneticRegular

/-! The deviation from free Maxwell is exponentially small in the absolute carrier frequency, uniformly over the spatial wave number. -/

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

def decay (M:Model) (x:ℝ):=2*M.δ*Real.exp (-M.a*√x)
variable (M)
theorem decay_nonneg (x:ℝ):0≤decay M x:=by have := M.nn;unfold decay;positivity
theorem fee_less:
    2*M.modulation (join q k)≤decay M (q^2):=by
  have r:√(q^2)≤‖join q k‖:=Real.sqrt_le_iff.mpr
    ⟨norm_nonneg _,by rw [length];exact le_add_of_nonneg_right (sq_nonneg _)⟩
  have a:=M.ha
  have c:Real.exp (-M.a*‖join q k‖)^2≤Real.exp (-M.a*√(q^2)):=by
    have d:Real.exp (-M.a*‖join q k‖)≤1:=
      exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (norm_nonneg _))
    rw [sq]
    exact (mul_le_of_le_one_left (exp_pos _).le d).trans
      (exp_le_exp.mpr (mul_le_mul_of_nonpos_left r (neg_nonpos.mpr a.le)))
  rw [Model.modulation,decay,←mul_assoc]
  exact mul_le_mul_of_nonneg_left c (mul_nonneg (by norm_num) M.nn)
theorem decay_limit:
    Tendsto (fun x=>x*decay M x) atTop (𝓝 0):=by
  have j:Tendsto Real.sqrt atTop atTop:=by
    apply tendsto_atTop.2
    intro y
    filter_upwards [eventually_ge_atTop (y^2)] with x l
    exact Real.le_sqrt_of_sq_le l
  have h:=(Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    (j.const_mul_atTop M.ha)
  have d:=(h.const_mul (2*M.δ/M.a^2))
  rw [mul_zero] at d
  refine d.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with x b
  simp only [Function.comp_apply,mul_pow,Real.sq_sqrt b,decay,neg_mul]
  have :=M.ha
  field_simp

end Magnetic
end Volume
end UV.HeatBulk
