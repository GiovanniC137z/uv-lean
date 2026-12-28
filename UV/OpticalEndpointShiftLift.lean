import UV.OpticalEndpointGapChart

/-! Transport on the universal cover. A real flat-bundle frequency, including a nonintegral holonomy, reads the Brownian lift before projection to the circle. -/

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
attribute [local instance] RadialCut.lawProb radial_stationary


def carrierPhase (j x:ℝ) := Complex.exp ((j:ℂ)*x*Complex.I)
theorem carrierPhase_c (j:ℝ) : Continuous (carrierPhase j) := by unfold carrierPhase;fun_prop
theorem carrierPhase_norm (j x:ℝ) : ‖carrierPhase j x‖=1 := by
  rw [carrierPhase,←Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I]
theorem carrierPhase_diff (j x y:ℝ) :
    carrierPhase j x*conj (carrierPhase j y)=carrierPhase j (x-y) := by
  rw [carrierPhase,carrierPhase,carrierPhase,←Complex.exp_conj,←Complex.exp_add]
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_sub]
  ring_nf
theorem carrierPhase_add (j x y:ℝ) :
    carrierPhase j x*carrierPhase j y=carrierPhase j (x+y) := by
  rw [carrierPhase,carrierPhase,carrierPhase,←Complex.exp_add,Complex.ofReal_add]
  ring_nf

def winding (j:ℝ) (q:M.History) := carrierPhase j (M.liftAngle q 0)
theorem winding_m (j:ℝ) : Measurable (M.winding j) :=
  (carrierPhase_c j).measurable.comp
    (M.lift_m.comp (f:=fun q:M.History=>(q,(0:ℝ))) (measurable_id.prodMk measurable_const))
theorem winding_unit (j:ℝ) (q:M.History) : ‖M.winding j q‖=1 := carrierPhase_norm _ _

theorem arm_lift (r:Bool) (q:M.History) {t:ℝ} (h:t∈Icc (0:ℝ) M.half.T) :
    M.half.liftAngle (M.segment r q) t=
      M.liftAngle q (if r then M.T-t else t)-M.liftAngle q M.half.T := by
  change M.frame r q (M.half.index (M.cut r q.1) t)-M.frame r q 1=_
  rw [M.frame_end,sub_zero,M.frame_at r q h,liftAngle,liftAngle,sub_sub_sub_cancel_right]

theorem wind_reflect (j:ℝ) (q:M.History) :
    M.reflected (M.half.winding j) q=M.winding j q := by
  have a:=left_mem_Icc.mpr M.half.ht.le
  simp only [reflected,winding,carrierPhase_diff,M.arm_lift false q a,M.arm_lift true q a,
    Bool.false_eq_true,if_false,if_true,sub_zero,sub_sub_sub_cancel_right]
  rw [show M.liftAngle q M.T=0 by rw [liftAngle,M.index_finish,sub_self],sub_zero]

theorem prefix_lift (q:M.History) (n:ℕ) {t:ℝ} (h:t∈Icc (0:ℝ) (M.shorter n).T) :
    (M.shorter n).liftAngle (M.prefixAt q n) t=
      M.liftAngle q t-M.liftAngle q (M.shorter n).T := by
  induction n generalizing t with
  | zero =>
    change M.liftAngle q t=M.liftAngle q t-M.liftAngle q M.T
    rw [show M.liftAngle q M.T=0 by rw [liftAngle,M.index_finish,sub_self],sub_zero]
  | succ n ih =>
    change (M.shorter n).half.liftAngle ((M.shorter n).segment false (M.prefixAt q n)) t=
      M.liftAngle q t-M.liftAngle q (M.shorter n).half.T
    rw [(M.shorter n).arm_lift false _ h,ih ((M.shorter n).toward false h),
      ih (M.shorter n).middle,sub_sub_sub_cancel_right]
    rfl

theorem prefix_wind (j:ℝ) (q:M.History) :
    Tendsto (fun n=>(M.shorter n).winding j (M.prefixAt q n)) atTop (𝓝 1) := by
  have c:Continuous (M.liftAngle q):=(q.2.1.continuous.comp (M.index_c q.1)).sub continuous_const
  have a := (carrierPhase_c j).continuousAt.tendsto.comp
    ((tendsto_const_nhds (x:=M.liftAngle q 0)).sub (c.continuousAt.tendsto.comp M.to_origin))
  simp only [sub_self,show carrierPhase j 0=1 by simp [carrierPhase]] at a
  exact a.congr (fun n=>(congrArg (carrierPhase j)
    (M.prefix_lift q n (left_mem_Icc.mpr (M.shorter n).ht.le))).symm)

end Model

end UV.OpticalMoment
