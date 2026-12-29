import UV.RelativisticFlightSymmetry

/-! The full phase may depend on the entire flight. Only the selected transverse component changes sign. No predictability or independence assumption on the coefficients is required. -/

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

def OddAt [Neg E] (σ:I→W→W) (v:I→W→E):Prop:=
  ∀ i j w,v j (σ i w)=if j=i then -v j w else v j w

omit [MeasurableSpace W] in
theorem OddAt.rest [AddCommGroup E] {v:I→W→E} (h:OddAt σ v) {i:I} {s:Finset I} (hi:i∉s) (w:W):
    (∑ j∈s,v j (σ i w))=∑ j∈s,v j w:=
  Finset.sum_congr rfl fun j hj=>(h i j w).trans (if_neg (by rintro rfl;contradiction))

omit [MeasurableSpace W] in
theorem OddAt.self [Neg E] {v:I→W→E} (h:OddAt σ v) (i:I) (w:W):v i (σ i w)= -v i w:=by
  rw [h i i w,if_pos rfl]

theorem even_average {f g:W→ℝ} {u:W→W} (p:MeasurePreserving u P P)
    (fm:Measurable f) (gm:Measurable g) (fp:∀ w,0≤f w) (gp:∀ w,0≤g w)
    (e:∀ w,f w+f (u w)=g w+g w):
    (∫⁻ w,ENNReal.ofReal (f w) ∂P)=∫⁻ w,ENNReal.ofReal (g w) ∂P:=by
  apply (ENNReal.mul_right_inj (a:=2) (by norm_num) (by simp)).mp
  rw [two_mul,two_mul]
  conv_lhs => rhs;rw [←p.lintegral_comp fm.ennreal_ofReal]
  rw [←lintegral_add_left fm.ennreal_ofReal,←lintegral_add_left gm.ennreal_ofReal]
  refine lintegral_congr fun w=>?_
  rw [←ENNReal.ofReal_add (fp _) (fp _),←ENNReal.ofReal_add (gp _) (gp _),e]

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem signed_variance {v:I→W→E} (mp:∀ i,MeasurePreserving (σ i) P P)
    (m:∀ i,Measurable (v i)) (h:OddAt σ v) (s:Finset I):
    (∫⁻ w,ENNReal.ofReal (‖∑ i∈s,v i w‖^2) ∂P)=
    ∫⁻ w,∑ i∈s,ENNReal.ofReal (‖v i w‖^2) ∂P:=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert i s hi ih=>
    simp_rw [Finset.sum_insert hi,add_comm (v i _)]
    let a:=fun w=>∑ j∈s,v j w
    have am:Measurable a:=Finset.measurable_sum s fun i _=>m i
    have b:=even_average (f:=fun w=>‖a w+v i w‖^2) (g:=fun w=>‖a w‖^2+‖v i w‖^2)
      (mp i) ((am.add (m i)).norm.pow_const 2)
      ((am.norm.pow_const 2).add ((m i).norm.pow_const 2)) (fun _=>sq_nonneg _)
      (fun _=>by positivity) (fun w=>by
        dsimp only
        rw [show a (σ i w)=a w from h.rest hi w,h.self,←sub_eq_add_neg,norm_add_sq_real,
          norm_sub_sq_real];ring)
    simp_rw [ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)] at b
    rw [b,lintegral_add_left (am.norm.pow_const 2).ennreal_ofReal,
      lintegral_add_left ((m i).norm.pow_const 2).ennreal_ofReal,add_comm]
    exact congrArg (_+·) ih


end UV.Flight
