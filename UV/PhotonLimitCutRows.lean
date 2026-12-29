import UV.PhotonLimitCutWindow

/-! A temporal gauge and an affine inclusion intertwine the exact directed operators. The source columns outside the active region vanish, while the output rows are allowed to propagate beyond it. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open UV.OpticalMoment UV.SectorPlane
open AllStrength Magnetic SlabKernel
open scoped ComplexInnerProductSpace
variable {X:Type} [MeasurableSpace X] {μ ν:Measure X}
namespace Window
variable (W:Window μ ν)
variable (p:Phase X)


def enter:=(p.act μ).comp W.take
def leave:=W.pad.comp (p.flip.act μ)
theorem retract (u:Lp ℂ 2 μ): W.enter p (W.leave p u)=u:=by
  rw [enter,leave,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,W.left,p.retract]

theorem enter_rep (v:Lp ℂ 2 ν):∀ᵐ x ∂μ,W.enter p v x=p.val x*v (W.shift x):=by
  filter_upwards [W.take_rep v,p.exact_act μ (W.take v)] with x a b
  exact b.trans (congrArg (p.val x*·) a)

structure Directed (U V:Bounded X):Prop where
  off:∀ᵐ x ∂ν,∀ᵐ y ∂ν,y∉W.active→U.val x y=0
  on:∀ᵐ x ∂μ,∀ᵐ y ∂μ,p.val x*U.val (W.shift x) (W.shift y)=V.val x y*p.val y

variable {W p} {U V:Bounded X}

theorem Directed.row (a:W.Directed p U V) (v:Lp ℂ 2 ν):
    ∀ᵐ x ∂ν,(∫ y,U.val x y*v y ∂ν)=∫ y,U.val x (W.shift y)*v (W.shift y) ∂μ:=by
  filter_upwards [a.off] with x t
  rw [W.law.integral_comp W.shift.measurableEmbedding (fun y=>U.val x y*v y),
    ←integral_indicator W.ma]
  apply integral_congr_ae
  filter_upwards [t] with y e
  by_cases k:y∈W.active
  · rw [indicator_of_mem k]
  simp only [indicator_of_notMem k,e k,zero_mul]

variable [IsFiniteMeasure ν]

theorem Directed.factors (a:W.Directed p U V) (v:Lp ℂ 2 ν):
    operator ν U (W.leave p (W.enter p v))=operator ν U v:=by
  let w:=W.leave p (W.enter p v)
  apply Lp.ext
  filter_upwards [operator_coe ν U w,operator_coe ν U v,a.row w,a.row v] with x b c d e
  rw [b,c,d,e]
  apply integral_congr_ae
  filter_upwards [W.enter_rep p w,W.enter_rep p v] with y l q
  have r:W.enter p w=W.enter p v:=W.retract p _
  rw [r,q] at l
  have s:p.val y≠0:=norm_ne_zero_iff.mp (by rw [p.unit];norm_num)
  rw [mul_left_cancel₀ s l]

variable [IsFiniteMeasure μ]

theorem Directed.restrict (a:W.Directed p U V) (v:Lp ℂ 2 ν):
    W.enter p (operator ν U v)=operator μ V (W.enter p v):=by
  apply Lp.ext
  filter_upwards [W.enter_rep p (operator ν U v),
    pull_ae _ W.shift.measurable W.le (operator_coe ν U v),
    pull_ae _ W.shift.measurable W.le (a.row v),a.on,
    operator_coe μ V (W.enter p v)] with x d b c h e
  rw [d,b,c,e,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [h,W.enter_rep p v] with y g r
  rw [←mul_assoc,g,r,mul_assoc]

end Window
end UV.PhotonLimit
