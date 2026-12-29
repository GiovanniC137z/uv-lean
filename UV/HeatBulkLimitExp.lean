import UV.HeatBulkBulkState
import UV.HeatBulkMomentBound

/-! Pass the exponential estimate to arbitrary limit laws by truncating a scalar exponential as a bounded weakly continuous observation. -/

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
open Fourier Testing
set_option synthInstance.maxHeartbeats 150000
variable {D:Law} (Y:State D Tests) (t:ℕ→Box)

variable (F:Tests) (s:ℝ)
def budgetExp (F:Tests) (s:ℝ):=exp (s^2*(Detector.total*(width*Model.gauge.w F)^2)/(1-M.δ)/2)
theorem sample_uniform:
    let S:=(Run.boxState M B).state
    Integrable (fun x=>exp (s*S.z x F)) (M.law B).μ ∧
    (∫ x,exp (s*S.z x F) ∂(M.law B).μ)≤M.budgetExp F s:=by
  obtain ⟨a,b⟩:=M.sample_exp B F s
  refine ⟨a,b.trans (exp_le_exp.mpr ?_)⟩
  exact div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (proxy_bound B F) (sq_nonneg _))
      (sub_pos.mpr M.small).le) (by norm_num)

def observeCap (F:Tests) (s:ℝ) (j:ℕ):Observation Tests:=
  BoundedContinuousFunction.mkOfBound
    ⟨fun z=>capped s j (z F),(capped_cont s j).comp (WeakDual.eval_continuous F)⟩ (j+(j:ℝ))
      (fun _ _=>(dist_le_norm_add_norm ..).trans (add_le_add (capped_le ..) (capped_le ..)))
theorem limit_exp (l:M.limitLaw Y):
    Integrable (fun x=>exp (s*Y.z x F)) D.μ ∧
    (∫ x,exp (s*Y.z x F) ∂D.μ)≤M.budgetExp F s:=by
  obtain ⟨u,_,a⟩:=l
  refine NonnegativeFatou.integrable_limit_of_bounded_integrals
    (u:=fun k x=>capped s k (Y.z x F)) (exp_pos _).le
    (fun k=>Integrable.of_bound ((capped_cont s k).measurable.comp
      (Y.measurable F)).aestronglyMeasurable _ (ae_of_all _ fun _=>capped_le ..))
    (fun k=>ae_of_all _ fun _=>capped_nn ..) ?_
    (((measurable_const.mul (Y.measurable F)).exp).aestronglyMeasurable)
    (ae_of_all _ fun _=>(exp_pos _).le) ?_
  · intro k
    refine le_of_tendsto' (a (observeCap F s k)).2.2 fun i=>?_
    obtain ⟨h,b⟩:=M.sample_uniform (u i) F s
    exact le_trans (integral_mono_of_nonneg (ae_of_all _ fun _=>capped_nn ..) h
      (ae_of_all _ fun _=>min_le_right ..)) b
  filter_upwards with x
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (exp (s*Y.z x F)))] with n r
  exact (min_eq_right r).symm

end Model
end Volume
end UV.HeatBulk
