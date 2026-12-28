import UV.OpticalEndpointCircleCutTime
import UV.OpticalEndpointCircleProcess

/-! Cutting the normal path gives the very same angle at every visited time on each half. This is pointwise, before integrating or taking the charged trace. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable {cal : Bool} (M : Model cal)
open CircleClock RadialCut ProbabilityTheory
theorem curve_m {D : Type} [MeasurableSpace D] {f : D→Curve} (m : ∀ u, Measurable (fun p=>f p u)) :
    Measurable f := by
  obtain ⟨d,hd⟩ := TopologicalSpace.exists_dense_seq unitInterval
  let g (p : Curve) := p ∘ d
  have cg : Continuous g := continuous_pi fun i=>continuous_eval_const _
  have ig : Function.Injective g := fun p q h=>ContinuousMap.ext fun u=>
    congrFun (hd.equalizer p.continuous q.continuous h) u
  exact (cg.measurableEmbedding ig).measurable_comp_iff.mp (measurable_pi_lambda _ fun _=>m _)

def frame (r : Bool) (q : M.History) :=
  CircleClock.side (M.timer q.1 false) (M.timer q.1 true) r q.2.1

theorem frame_m (r : Bool) : Measurable (M.frame r) := by
  apply curve_m
  intro u
  have l : Measurable (fun q : M.History=>M.timer q.1 false) := (M.timer_m false).comp measurable_fst
  have z : Measurable (fun q : M.History=>M.timer q.1 true) := (M.timer_m true).comp measurable_fst
  have k : Measurable (fun q : M.History=> CircleClock.moment (M.timer q.1 false) (M.timer q.1 true) r u) := by
    cases r
    · exact l.mul measurable_const
    · exact (l.add z).sub (z.mul measurable_const)
  have e : Measurable (fun q : M.History=>q.2.1) := measurable_snd.fst
  exact (continuous_eval.measurable.comp (e.prodMk (chart stamp_m (l.add z) k))).sub
    (continuous_eval.measurable.comp (e.prodMk (chart stamp_m (l.add z) l)))

def segment (r : Bool) (q : M.History) : M.half.History :=
  (M.cut r q.1,M.frame r q,M.angle q M.half.T)
theorem segment_m (r : Bool) : Measurable (M.segment r) :=
  ((M.cut_m r).comp measurable_fst).prodMk ((M.frame_m r).prodMk
    (chart (f:=M.angle) (g:=id) (k:=fun _=>M.half.T) M.angle_m measurable_id measurable_const))

theorem segment_r (r : Bool) (q : M.History) {t : ℝ} (ht : t∈Icc (0:ℝ) M.half.T) :
    (M.segment r q).1.val t=q.1.val (if r then M.T-t else t) := M.cut_val _ _ ht

theorem frame_end (r : Bool) (q : M.History) : M.frame r q 1=0 := by
  have e : CircleClock.moment (M.timer q.1 false) (M.timer q.1 true) r 1 = M.timer q.1 false := by
    cases r <;> simp [CircleClock.moment]
  change q.2.1 (stamp _ (CircleClock.moment _ _ _ 1))-q.2.1 (stamp _ _)=0
  rw [e,sub_self]

theorem middle : M.half.T∈Icc (0:ℝ) M.T :=
  ⟨M.half.ht.le,half_le_self M.ht.le⟩

theorem toward (r : Bool) {t : ℝ} (ht : t∈Icc (0:ℝ) M.half.T) :
    (if r then M.T-t else t)∈Icc (0:ℝ) M.T := by
  have h := local_in M.ht r t
  change t∈Icc (0:ℝ) (M.T/2) at ht
  rw [localTime,cap_val ht] at h
  exact h

theorem frame_at (r : Bool) (q : M.History) {t : ℝ} (ht : t∈Icc (0:ℝ) M.half.T) :
    M.frame r q (M.half.index (M.cut r q.1) t)=
      q.2.1 (M.index q.1 (if r then M.T-t else t))-q.2.1 (M.index q.1 M.half.T) := by
  change q.2.1 (stamp (M.timer q.1 false+M.timer q.1 true)
    (CircleClock.moment _ _ _ _))-q.2.1 (stamp _ _)=_
  rw [M.visit _ _ ht,M.timer_sum,M.timer_left,index,index,M.clip_self (M.toward r ht),M.clip_self M.middle]

theorem segment_angle (r : Bool) (q : M.History) {t : ℝ} (ht : t∈Icc (0:ℝ) M.half.T) :
    M.half.angle (M.segment r q) t=M.angle q (if r then M.T-t else t) := by
  change M.angle q M.half.T+((M.frame r q (M.half.index (M.cut r q.1) t)-M.frame r q 1:ℝ):Theta)=_
  rw [M.frame_end,sub_zero,M.frame_at r q ht,angle,angle,liftAngle,liftAngle,
    add_assoc,←AddCircle.coe_add]
  congr 2
  abel

end Model

end UV.OpticalMoment
