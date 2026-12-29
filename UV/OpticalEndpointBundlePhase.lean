import UV.OpticalEndpointBundleNeutral
import UV.OpticalEndpointRotorDeck
import UV.OpticalEndpointInfiniteDerivative

/-! Unitary endpoint factors act on the actual spinor L² of the cell. Their operator bound is independent of the spatial frequency and of the flux. -/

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
variable (M : Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open AllStrength Magnetic UV.FixedShell Clifford
open scoped Matrix Matrix.Norms.L2Operator
open scoped Classical

open UV.SlabPhoton.Vacuum Rotor


variable (z:Mesh→ℂ) (m:Measurable z) (a:∀x, ‖z x‖=1)

include m a in
theorem phase_mem (v:M.Space) : MemLp (fun x=>z x*v x) 2 M.meshLaw :=
  (Lp.memLp v).congr_norm (m.aestronglyMeasurable.mul (Lp.aestronglyMeasurable v))
    (.of_forall fun x=>by simp [a])

def phaseAct : M.Space→L[ℂ]M.Space :=
  let F (v:M.Space):=(M.phase_mem z m a v).toLp _
  have E (v:M.Space) : ∀ᵐ x ∂M.meshLaw, F v x=z x*v x := (M.phase_mem z m a v).coeFn_toLp
  LinearMap.mkContinuous
    { toFun:=F
      map_add' :=by
        intro v w
        apply Lp.ext
        filter_upwards [E (v+w),E v,E w,Lp.coeFn_add (F v) (F w),Lp.coeFn_add v w] with x h l r b c
        change F (v+w) x=(F v+F w) x
        rw [h,c,b,Pi.add_apply,Pi.add_apply,l,r,mul_add]
      map_smul' :=by
        intro c v
        apply Lp.ext
        filter_upwards [E (c • v),E v,Lp.coeFn_smul c (F v),Lp.coeFn_smul c v] with x h l b d
        change F (c • v) x=(c • F v) x
        rw [h,d,b,Pi.smul_apply,Pi.smul_apply,l,smul_eq_mul,smul_eq_mul,mul_left_comm] }
    1 (fun v=>by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [E v] with x h
      change ‖F v x‖≤1*‖v x‖
      rw [h,norm_mul,a])

theorem phase_rep (v:M.Space) :
    ∀ᵐ x ∂M.meshLaw,M.phaseAct z m a v x=z x*v x := (M.phase_mem z m a v).coeFn_toLp

theorem phase_isometry (v:M.Space) : ‖M.phaseAct z m a v‖=‖v‖ := by
  have eq : ∀ᵐ x ∂M.meshLaw, ‖M.phaseAct z m a v x‖=‖v x‖:=by
    filter_upwards [M.phase_rep z m a v] with x h
    rw [h,norm_mul,a,one_mul]
  apply le_antisymm
  · rw [←one_mul ‖v‖]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    exact eq.mono fun x h=>by rw [one_mul,h]
  rw [←one_mul ‖M.phaseAct z m a v‖]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  exact eq.mono fun x h=>by rw [one_mul,h]

def gaugeAction (L:ℝ) (k:Site) :=
  M.phaseAct (fun x=>omegaGaugeEndpoint k x.1 L)
    (by unfold omegaGaugeEndpoint omegaPhase;fun_prop) (fun _=>omega_phase_norm _)

theorem gauge_isometry (L:ℝ) (k:Site) (v:M.Space) : ‖M.gaugeAction L k v‖=‖v‖ :=
  M.phase_isometry ..

end Model

end UV.OpticalMoment
