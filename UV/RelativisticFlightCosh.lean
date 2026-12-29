import UV.RelativisticFlightSign
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! Symmetrizing one label at a time replaces the hyperbolic cosine of the full sum by a product. This also handles every repeated mark of a single jump. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Flight

set_option maxHeartbeats 1300000

open UV.SectorPlane ProbabilityTheory
open scoped NNReal RealInnerProductSpace Classical
local notation "S" => Spatial
variable {W I E:Type} [MeasurableSpace W] {P:Measure W}
variable {σ:I→W→W}
open Finset

theorem cosh_meas {a:W→ℝ} (h:Measurable a):Measurable (fun w=>cosh (a w)):=
  Real.continuous_cosh.measurable.comp h

theorem signed_cosh_aux {v:I→W→ℝ} (mp:∀ i,MeasurePreserving (σ i) P P)
    (m:∀ i,Measurable (v i)) (h:OddAt σ v) (s:Finset I)
    (g:W→ℝ) (gm:Measurable g) (gp:∀ w,0≤g w) (ge:∀ i w,g (σ i w)=g w):
    (∫⁻ w,ENNReal.ofReal (g w * cosh (∑ i∈s,v i w)) ∂P)=
    ∫⁻ w,ENNReal.ofReal (g w * ∏ i∈s,cosh (v i w)) ∂P:=by
  classical
  induction s using Finset.induction_on generalizing g with
  | empty=>simp
  | @insert i s hi ih=>
    simp_rw [Finset.sum_insert hi,Finset.prod_insert hi,add_comm (v i _),←mul_assoc]
    let a:=fun w=>∑ j∈s,v j w
    have am:Measurable a:=Finset.measurable_sum s fun i _=>m i
    have g':=gm.mul (cosh_meas (m i))
    have p':∀ w,0≤g w * cosh (v i w):=fun w=>mul_nonneg (gp w) (cosh_pos _).le
    have e':∀ j w,g (σ j w) * cosh (v i (σ j w))=g w*cosh (v i w):=by
      intro j w
      rw [ge,h j i w];split <;> simp
    rw [←ih _ g' p' e']
    refine even_average (mp i) (gm.mul (cosh_meas (am.add (m i)))) (g'.mul (cosh_meas am))
      (fun w=>mul_nonneg (gp w) (cosh_pos _).le) (fun w=>mul_nonneg (p' w) (cosh_pos _).le) ?_
    intro w
    rw [ge,h.rest hi,h.self,←sub_eq_add_neg,Real.cosh_add,Real.cosh_sub]
    ring

theorem signed_cosh {v:I→W→ℝ} (mp:∀ i,MeasurePreserving (σ i) P P)
    (m:∀ i,Measurable (v i)) (h:OddAt σ v) (s:Finset I):
    (∫⁻ w,ENNReal.ofReal (cosh (∑ i∈s,v i w)) ∂P)=
    ∫⁻ w,ENNReal.ofReal (∏ i∈s,cosh (v i w)) ∂P:=by
  simpa only [one_mul] using signed_cosh_aux mp m h s (fun _=>1) measurable_const
    (fun _=>zero_le_one) (fun _ _=>rfl)

theorem cosh_small {x:ℝ} (h:|x|≤1):cosh x≤1+x^2:=by
  have a:0≤x^2/2:=by positivity
  have b:x^2/2≤1:=by nlinarith [sq_abs x,abs_nonneg x]
  have c:=Real.abs_exp_sub_one_le (x:=x^2/2) (by rwa [abs_of_nonneg a])
  rw [abs_of_nonneg a] at c
  linarith [(abs_le.mp c).2,Real.cosh_le_exp_half_sq x]


end UV.Flight
