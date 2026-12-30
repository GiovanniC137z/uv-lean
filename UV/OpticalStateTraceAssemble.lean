import UV.OpticalStateTraceRebuild

/-! Conversely every allowed sequence of columns defines a positive operator, without a chosen normal basis. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.OpticalMoment.StateTrace

set_option maxHeartbeats 1500000

open UV.WilsonForm.AngularVacuum UV.ThermalPair.Duhamel UV.OpticalMoment.Model
open scoped ComplexInnerProductSpace

open UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed UV.MovingChargedDepth
open Product CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open UV.FixedShell (Coeff)
open UV.FixedShell.Coeff

open ContinuousLinearMap

def rank (v : State) := (innerSL ℂ v).smulRight v
def state (d : Preparation) := ∑' i, rank (d.v i)

theorem state_sum (d : Preparation) :
    HasSum (fun i => rank (d.v i)) (state d) :=
  (d.trace.of_norm_bounded (f := fun i => rank (d.v i)) fun i => by
    simp [rank,norm_smulRight_apply,pow_two]).hasSum

theorem state_diag (d : Preparation) (z : State) :
    HasSum (fun i => (↑(‖⟪d.v i,z⟫_ℂ‖^2) : ℂ)) ⟪state d z,z⟫_ℂ := by
  have g := (innerSL ℂ z).hasSum ((ContinuousLinearMap.apply ℂ State z).hasSum (state_sum d))
  let h := Complex.conjCLE.toContinuousLinearMap
  have b : HasSum (fun i => (↑(‖⟪d.v i,z⟫_ℂ‖^2) : ℂ)) ⟪z,state d z⟫_ℂ := by
    refine g.congr_fun fun i => ?_
    change _ = ⟪z,⟪d.v i,z⟫_ℂ • d.v i⟫_ℂ
    rw [inner_smul_right,←inner_conj_symm (𝕜 := ℂ) z (d.v i),Complex.mul_conj',
      Complex.ofReal_pow]
  have t := h.hasSum b
  simpa only [h,ContinuousLinearEquiv.coe_coe,Complex.conjCLE_apply,
    Complex.conj_ofReal,inner_conj_symm] using t

theorem state_represents (d : Preparation) : Represents d.v (state d) := by
  intro z
  simpa only [Complex.reCLM_apply,Complex.ofReal_re] using Complex.reCLM.hasSum (state_diag d z)

theorem state_positive (d : Preparation) : (state d).IsPositive := by
  apply (state d).isPositive_iff_complex.mpr
  intro z
  have p := state_represents d z
  refine ⟨(Complex.ofRealCLM.hasSum p).unique (state_diag d z),?_⟩
  exact (tsum_nonneg fun i => sq_nonneg ‖⟪d.v i,z⟫_ℂ‖).trans_eq p.tsum_eq

end UV.OpticalMoment.StateTrace
