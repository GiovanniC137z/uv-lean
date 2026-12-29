import UV.HeatBulkFreeProxy
import UV.HeatBulkGaugeProxy
import UV.HeatBulkSourceLaw
import UV.HeatBulkConverges

/-! The variance proxy in the unnumbered display after the bulk theorem, for every real charge in the weak regime and every real vector Schwartz test. -/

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
namespace Model
variable (M:Model) (B:Box)
open Fourier Testing Tempered
set_option synthInstance.maxHeartbeats 150000

variable (F:Tests) (s:ℝ)

theorem subGaussian:
    Summable (summandFree B F) ∧
    proxy B F≤Detector.total*(width*Model.gauge.w F)^2 ∧
    ExpBound (M.law B) (M.realField B F) s
      (exp (s^2*proxy B F/(1-M.δ)/2)):=by
  obtain ⟨i,p⟩:=full_exp B.pos B.big M.ha M.hm M.e (Fourier.packed B F) M.small s
  refine ⟨(uniform_proxy B F).1,proxy_bound B F,i,p.trans (exp_le_exp.mpr ?_)⟩
  exact div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (packed_proxy B F) (sq_nonneg _))
      (sub_pos.mpr M.small).le) (by norm_num)

theorem sample_exp:
    let S:=(Run.boxState M B).state
    Integrable (fun x=>exp (s*S.z x F)) (M.law B).μ ∧
    (∫ x,exp (s*S.z x F) ∂(M.law B).μ)≤exp (s^2*proxy B F/(1-M.δ)/2):=by
  intro S
  obtain ⟨i,p⟩:=(M.subGaussian B F s).2.2
  have e:(fun x=>exp (s*S.z x F))=ᵐ[(M.law B).μ] fun x=>exp (s*M.realField B F x):=by
    filter_upwards [(Run.boxState M B).reads F] with x h
    exact congrArg (fun z=>exp (s*z)) h
  exact ⟨i.congr e.symm,(integral_congr_ae e).trans_le p⟩

end Model
end Volume
end UV.HeatBulk
