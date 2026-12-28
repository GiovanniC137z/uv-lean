import UV.OpticalEndpointGapTolerance
import UV.OpticalEndpointGapObservations

/-! Endpoint-weighted integration with the actual angular penalty and an optional exponential of the inverse three-halves power of the path minimum. -/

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

def radialMajor (v w:Boundary) (A D ε:ℝ) (p:M.Path) :=
  observations v w p*exp (M.ledger A D ε p)
theorem radialMajor_nn (v w:Boundary) (A D ε:ℝ) (p:M.Path) :
    0≤M.radialMajor v w A D ε p :=
  mul_nonneg (obs_nn _ _ _) (exp_nonneg _)

theorem radial_reserve (P:Power) (A D:ℝ) {ε:ℝ} (he:0<ε) :
    ∃ C:ℝ,0≤C ∧ ∀ v w:Boundary,
      (∫⁻ p,ENNReal.ofReal (M.radialMajor v w A D ε p)*M.pay P p ∂M.law)≤
        ENNReal.ofReal (UV.OpticalMoment.size v*(C*UV.OpticalMoment.size w)) := by
  obtain ⟨L,h,b⟩:=observation_bound M.ht
  let g:=M.control A D ε P.n
  have i:MemLp g 2 M.law:=M.control_two he A D P.n
  let R:=sqrt (∫ p,g p^2 ∂M.law)
  have z:0≤R:=sqrt_nonneg _
  have y:=P.nn
  refine ⟨P.c*L*R,by positivity,fun v w=>?_⟩
  obtain ⟨j,s⟩:=b v w
  let f:=observations (T:=M.T) v w
  have k:Integrable (fun p=>f p*g p) M.law:=j.integrable_mul i
  have e (p:M.Path) : ENNReal.ofReal (M.radialMajor v w A D ε p)*M.pay P p=
      ENNReal.ofReal (P.c*(f p*g p)) := by
    rw [pay,←ENNReal.ofReal_mul (M.radialMajor_nn ..)]
    unfold f g radialMajor control price
    congr 1;ring
  rw [lintegral_congr e,←ofReal_integral_eq_lintegral_ofReal (k.const_mul P.c)
    (ae_of_all _ fun _=>mul_nonneg y (mul_nonneg (obs_nn ..) (M.control_nn ..))),integral_const_mul]
  have a:=integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f:=f) (g:=g) (ae_of_all M.law fun _=>obs_nn ..) (ae_of_all M.law fun _=>M.control_nn ..)
    (by simpa using j) (by simpa using i)
  simp only [rpow_two,←sqrt_eq_rpow] at a
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_left (a.trans (mul_le_mul_of_nonneg_right s z)) y).trans_eq ?_
  ring

theorem arbitrary_radial (P:Power) (A D:ℝ) {ε:ℝ} (he:0<ε) :
    ∃ C:ℝ,0≤C ∧ ∀ v w:RadialL2,
      (∫⁻ p,ENNReal.ofReal (M.radialMajor (endpoint v) (endpoint w) A D ε p)*M.pay P p ∂M.law)≤
        ENNReal.ofReal (‖v‖*(C*‖w‖)) := by
  obtain ⟨C,c,b⟩:=M.radial_reserve P A D he
  exact ⟨C,c,fun v w=>by simpa only [endpoint_norm] using b (endpoint v) (endpoint w)⟩

end Model

end UV.OpticalMoment
