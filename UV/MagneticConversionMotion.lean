import UV.MagneticConversionScreen
import UV.MagneticConversionVector

/-! Strong continuity of the co-moving frame and its action on variable packets. All three spatial components translate together. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.MovingGauss
local notation "S" => Spatial
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω}
local notation "X" => Lp ℂ 2 μ
variable {Λ:Type} [MeasurableSpace Λ] {η:Measure Λ}
local notation "N" => Lp ℂ 2 η


namespace Free
variable (F:Free μ)

theorem char_cont (v:X):Continuous (charFun (F.momentum v)):=by
  change Continuous fun c=>∫ k:S,osc k c ∂F.momentum v
  refine continuous_of_dominated (bound:=fun _:S=>(1:ℝ)) (fun c=>?_) (fun _=>.of_forall fun _=>by simp)
    (integrable_const _) (.of_forall fun x=>?_)
  · exact (show Continuous (fun k=>osc k c) by unfold osc phase;fun_prop).aestronglyMeasurable
  unfold osc phase;fun_prop

theorem U_cont (v:X):Continuous (fun c=>F.U c v):=by
  apply continuous_iff_continuousAt.mpr
  intro c
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have h (b:S):‖F.U b v-F.U c v‖^2=‖v‖^2-2*(charFun (F.momentum v) (-b+c)).re+‖v‖^2:=by
    have q:‖F.U b v-F.U c v‖^2=‖F.U b v‖^2-2*⟪F.U b v,F.U c v⟫.re+‖F.U c v‖^2:=
      norm_sub_sq (𝕜:=ℂ) _ _
    rwa [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map,F.U_move,←F.U_add,←F.char] at q
  have g:Continuous (fun b=>‖F.U b v-F.U c v‖):=by
    have a:Continuous (fun b=>‖F.U b v-F.U c v‖^2):=by
      simp_rw [h]
      have j:=F.char_cont v
      fun_prop
    simpa using a.sqrt
  simpa using g.tendsto c

theorem U_path {v:S→X} (m:Continuous v):Continuous (fun c=>F.U c (v c)):=by
  apply continuous_iff_continuousAt.mpr
  intro c
  have a:ContinuousAt (fun b=>F.U b (v c)) c:=(F.U_cont (v c)).continuousAt
  have g:ContinuousAt (fun b=>F.U b (v b)-F.U b (v c)) c:=by
    rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_self,sub_zero,←map_sub,LinearIsometryEquiv.norm_map]
    exact tendsto_iff_norm_sub_tendsto_zero.mp (m.tendsto c)
  simpa only [sub_add_cancel] using g.add a
end Free


end UV.Conversion
