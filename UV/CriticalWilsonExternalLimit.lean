import UV.CriticalWilsonClosure
import UV.CriticalWilsonInput

/-! Summing the smoothed external modes preserves a single Gaussian majorant at every finite order. This also covers all pre-readout shift derivatives. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.FurtherCurvatureShell
open UV.NextCurvatureLaw UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential
open UV.HeatLinkMaxwell UV.ContinueCurvatureModes UV.ResumeCurvatureRawBounds
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open scoped RealInnerProductSpace Classical
local notation "V" => OSFourSpace
variable (D:ChordFrame)
namespace Modes
open UV.ContinueCurvatureGaussian UV.ResumeCurvatureRawIdentity
local notation "Slot" => ModeSlot 4
local notation "μ" => commonGaussian 4
variable {Y:Data} {k:MeanZeroMode}
variable {D}
variable {I:Type} [Fintype I]
local notation "E" => (I→ℝ)

theorem Rapid.lifted (h:Rapid D Y):Lifted D (fun X=>(linear (current D Y) X:ℂ)):=by
  obtain ⟨C,c,b⟩:=h.current_ok
  have v:Moment chordSize:=⟨initial_budget.nn,initial_budget.meas,initial_budget.integ⟩
  refine ⟨Complex.continuous_ofReal.measurable.comp h.current_ok.meas,partialCurrent D Y,_,
    fun S=>partial_fixed S,(Moment.const c).mul v,fun S X=>?_,fun X=>
      Complex.continuous_ofReal.continuousAt.tendsto.comp (h.read_current X)⟩
  simp only [partialCurrent,Complex.norm_real,←current_pair,←Finset.sum_product']
  let s:=S ×ˢ (Finset.univ:Finset (Fin 2 × Fin 4))
  have a (i:Slot):0≤rawWeight (sample X) i:=mul_nonneg (rawRegularization_nonneg _) (abs_nonneg _)
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i∈s,C*rawWeight (sample X) i:=by
      refine Finset.sum_le_sum fun i _=>?_
      rw [Real.norm_eq_abs,abs_mul,rawWeight,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (b i) (abs_nonneg _)
    _ = C*∑ i∈s,rawWeight (sample X) i:=(Finset.mul_sum ..).symm
    _ ≤ _:=mul_le_mul_of_nonneg_left (((sample_summable X).sum_le_tsum s (fun i _=>a i)).trans
      (le_add_of_nonneg_left zero_le_one)) c

theorem Input.lifted (P:Input D I) (l:List E):
    Lifted D (varyMany l P.family.change 0):=by
  let A (Z:Sample→ℝ):=Lifted D (fun X=>(Z X:ℂ))
  have d:P.family.carries A:=by
    intro i
    refine ⟨?_,(P.pr i).lifted⟩
    change Lifted D (fun X=>(linear (lift D (P.shift i)) X:ℂ))
    rw [(P.tr i).lift_current]
    exact (P.sr i).dual_ok.lifted
  exact ((P.family.variation d).many l).lifted fun _ a=>a

end Modes
end UV.CriticalWilson
