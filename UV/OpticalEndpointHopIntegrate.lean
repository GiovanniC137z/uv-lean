import UV.OpticalEndpointHopReserve
import UV.OpticalEndpointHopGraph

/-! Integrate the actual boundary observations and the new pathwise graph bound at once. The estimate depends on the endpoint norms, including for complex preparations. -/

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
open Hopping
open Gap

theorem controlled_radial {P:M.Path→ℝ} (b:M.Controlled P) (A D:ℝ) {ε:ℝ} (he:0<ε) :
    ∃ C:ℝ,0≤C ∧ ∀ v w:RadialL2,
      (∫⁻ p,ENNReal.ofReal (M.radialMajor (endpoint v) (endpoint w) A D ε p)*
        ENNReal.ofReal (P p) ∂M.law) ≤ ENNReal.ofReal (‖v‖*(C*‖w‖)) := by
  obtain ⟨L,h,y⟩:=observation_bound M.ht
  let g:=fun p=>P p*exp (M.ledger A D ε p)
  have i:MemLp g 2 M.law:=by simpa only [pow_one] using b.2.2 1 A D ε he
  have u (p:M.Path):0≤g p:=mul_nonneg (b.2.1 p) (exp_nonneg _)
  let R:=sqrt (∫ p,g p^2 ∂M.law)
  have z:0≤R:=sqrt_nonneg _
  refine ⟨L*R,by positivity,fun v w=>?_⟩
  obtain ⟨j,s⟩:=y (endpoint v) (endpoint w)
  simp only [endpoint_norm] at s
  let f:=observations (T:=M.T) (endpoint v) (endpoint w)
  have k:Integrable (fun p=>f p*g p) M.law:=j.integrable_mul i
  have e (p:M.Path) :
      ENNReal.ofReal (M.radialMajor (endpoint v) (endpoint w) A D ε p)*ENNReal.ofReal (P p)=
        ENNReal.ofReal (f p*g p) := by
    rw [←ENNReal.ofReal_mul (M.radialMajor_nn ..)]
    unfold f g radialMajor
    congr 1;ring
  rw [lintegral_congr e,←ofReal_integral_eq_lintegral_ofReal k
    (ae_of_all _ fun p=>mul_nonneg (obs_nn ..) (u p))]
  have a:=integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f:=f) (g:=g) (ae_of_all M.law fun _=>obs_nn ..) (ae_of_all M.law u)
    (by simpa using j) (by simpa using i)
  simp only [rpow_two,←sqrt_eq_rpow] at a
  apply ENNReal.ofReal_le_ofReal
  refine (a.trans (mul_le_mul_of_nonneg_right s z)).trans_eq ?_
  ring

variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {n : ℕ} {l r j k : List (Fin n)} {ν : Measure Y} {ρ : Measure Z} [SFinite ν] [SFinite ρ]

omit [SFinite ν] in
theorem wide_cost {F : M.Base X n × Y→ℂ} (h : M.Wide l r ν F)
    (u : exactList l) (v : exactList r) :
    ∃ P:M.Path→ℝ,M.Controlled P ∧ ∀ A : M.Path × X→ℂ,∀ p : M.Path,
      M.inside p→Gap.envelope p≠⊤→∀ x : X,
      (∫⁻ q,‖M.integrand A F (p,x,q)‖ₑ ∂carriers n ν)≤‖A (p,x)‖ₑ*ENNReal.ofReal (P p) := by
  obtain ⟨_,Q,b⟩:=h
  refine ⟨_,(M.const_control (by norm_num : (0:ℝ)≤2)).mul
    ((M.price_control Q).mul (M.radiation_control.pow n)),?_⟩
  intro A p hp g x
  simp only [integrand,enorm_mul]
  rw [lintegral_const_mul' _ _ enorm_ne_top,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),
    ENNReal.ofReal_ofNat,ENNReal.ofReal_mul (M.price_nn _ _),
    ENNReal.ofReal_pow (M.radiation_control.2.1 p)]
  exact mul_le_mul' le_rfl ((b p hp g x).close u v)

end Model

end UV.OpticalMoment
