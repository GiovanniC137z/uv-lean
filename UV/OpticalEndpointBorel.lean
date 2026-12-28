import UV.OpticalEndpointKernel
import UV.OpticalEndpointMeasurable

/-! The causal branch, coincident branch, and both propagating columns are measurable jointly in a varying potential and both vertex times. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Flow

variable {Ω : Type*} [MeasurableSpace Ω] (m T : ℝ)
    {V : Ω→ℝ→ℂ} {s t : Ω→ℝ}

theorem turn_m (v : Measurable (Function.uncurry V)) :
    Measurable (fun z : Ω × ℝ=>turn T (V z.1) z.2) :=
  continuous_star.measurable.comp (v.comp
    (measurable_fst.prodMk (measurable_const.sub measurable_snd)))

theorem x_m (v : Measurable (Function.uncurry V)) (h : ∀ a,Continuous (V a))
    (hs : Measurable s) : Measurable (fun a=>x m (V a) (s a)) :=
  ((series_m m v h).comp (measurable_id.prodMk hs)).fst

theorem y_m (v : Measurable (Function.uncurry V)) (h : ∀ a,Continuous (V a))
    (hs : Measurable s) : Measurable (fun a=>y m (V a) (s a)) :=
  ((series_m m v h).comp (measurable_id.prodMk hs)).snd

theorem in_m (v : Measurable (Function.uncurry V)) (h : ∀ a,Continuous (V a))
    (hs : Measurable s) (i : Bool) :
    Measurable (fun a=>incoming m (V a) i (s a)) ∧
    Measurable (fun a=>incomingDual m (V a) i (s a)) := by
  cases i
  · exact ⟨x_m m v h hs,y_m m v h hs⟩
  · exact ⟨y_m m v h hs,(x_m m v h hs).neg⟩

theorem out_m (v : Measurable (Function.uncurry V)) (h : ∀ a,Continuous (V a))
    (hs : Measurable s) (i : Bool) :
    Measurable (fun a=>outgoing m T (V a) i (s a)) ∧
    Measurable (fun a=>outgoingDual m T (V a) i (s a)) := by
  have f:=x_m m (V:=fun a=>turn T (V a)) (turn_m T v)
    (fun a=>turn_ct T (h a)) (show Measurable (fun a=>T-s a) from measurable_const.sub hs)
  have g:=y_m m (V:=fun a=>turn T (V a)) (turn_m T v)
    (fun a=>turn_ct T (h a)) (show Measurable (fun a=>T-s a) from measurable_const.sub hs)
  cases i
  · exact ⟨g,f⟩
  · exact ⟨f.neg,g⟩

theorem green_m (v : Measurable (Function.uncurry V)) (h : ∀ a,Continuous (V a))
    (hs : Measurable s) (ht : Measurable t) (i j : Bool) :
    Measurable (fun a=>green m T (V a) i j (t a) (s a)) := by
  have d:=y_m m v h (s:=fun _=>T) measurable_const
  exact Measurable.ite (measurableSet_le hs ht)
    (((out_m m T v h ht i).1.mul (in_m m v h hs j).2).div d)
    (((in_m m v h ht i).1.neg.mul (out_m m T v h hs j).2).div d)

end Flow

end UV.OpticalMoment
