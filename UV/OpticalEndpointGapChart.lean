import UV.OpticalEndpointGapResult
import UV.OpticalEndpointCircleSchedule
import UV.OpticalEndpointReadings

/-! The actual unscaled chart and the angular reduction. On the right side the endpoint Fourier character is integrated against the same clock noise as the charged process. -/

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
variable (M : Model false)
open Gap

open CircleClock RadialCut ProbabilityTheory
def unscaled : Model false := {M with a:=1,ha:=zero_lt_one,bias:=0}

theorem unscaled_data (p:M.Path) {t:ℝ} (h:t∈Icc (0:ℝ) M.T) (k:Site) :
    M.unscaled.κ*M.unscaled.pulse (p.val t)^2=M.κ*p.val t ∧
    M.unscaled.aperture p t=p.val t ∧ M.unscaled.charged k=M.momentum k ∧
    M.unscaled.symbol (p.val t) (M.unscaled.charged k)=
      M.g*‖M.momentum k‖^M.E.b*exp (-(M.κ*p.val t)*‖M.momentum k‖^2) := by
  have e:=M.unscaled.moving_readout (p.property t h)
  have z:M.unscaled.charged k=M.momentum k:=add_zero _
  rw [aperture,symbol,z,e.1,e.2]
  exact ⟨rfl,one_mul _,rfl,rfl⟩

theorem integer_heat (j:ℤ) (p:M.Path) (θ:Theta) :
    (M.angular j p:ℂ)=(exp (-(energy*M.T)):ℂ)*
      (∫ z,fourier j (M.angle (M.plant p z θ) M.T-M.angle (M.plant p z θ) 0) ∂noise) := by
  have e:=M.scheduled_heat p θ (fun _:Unit=>j) (fun _=>0) (fun _=>M.T)
    (fun _=>left_mem_Icc.mpr M.ht.le) (fun _=>right_mem_Icc.mpr M.ht.le) (fun _=>M.ht.le)
    (fun i k h=>False.elim (h (Subsingleton.elim _ _)))
  simp only [Fintype.prod_unique,M.clock_zero,sub_zero] at e
  rw [e,angular,neg_add,exp_add,Complex.ofReal_mul]

end Model

end UV.OpticalMoment
