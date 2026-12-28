import UV.OpticalEndpointGapRadial
import UV.OpticalEndpointCircleStates

/-! The angular contraction costs exactly the two radial L² profiles. All visits in the numerator, including simultaneous overlapping loops, can use a single trajectory. -/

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

def mass (v w : State) (q : M.History) :=
  ‖v (M.endAt 0 q)‖ₑ*‖w (M.endAt M.T q)‖ₑ

theorem mass_m (v w : State) : Measurable (M.mass v w) :=
  ((state_m v).comp (M.end_m 0)).enorm.mul ((state_m w).comp (M.end_m M.T)).enorm

theorem endpoints_ae (v : State) (t : ℝ) : ∀ᵐ p ∂M.law,valid v (p.val t) := by
  have h : ∀ᵐ r ∂M.law.map (fun p=>p.val t),valid v r := by
    rw [neutral_continuous_radial_marginal M.ht t]
    exact sections v
  exact ae_of_ae_map (observe t).aemeasurable h

theorem mass_cost (v w : State) : ∀ᵐ p ∂M.law,∀ z : Noise,
    (∫⁻ θ,M.mass v w (M.plant p z θ) ∂haar) ≤
      ENNReal.ofReal ((profile v).f (p.val 0)*(profile w).f (p.val M.T)) := by
  filter_upwards [M.endpoints_ae v 0,M.endpoints_ae w M.T] with p hv hw
  intro z
  simp only [mass,endAt,location,M.plant_angle]
  exact haar_cost hv hw _ _

def strength := if cal then (0:ℝ) else M.barrier.val
def hold (p:M.Path) := exp (-(M.strength*M.clock p M.T))
def allowance (c:ℝ) (p:M.Path) :=
  if cal then exp (c*M.B p) else exp (c*M.B p - M.barrier.val*M.clock p M.T)
def toll (P : Power) (c : ℝ) (p : M.Path) :=
  ENNReal.ofReal (M.allowance c p)*M.pay P p

theorem B_m : Measurable M.B := by
  cases cal with
  | true => exact occupy_m M.E.cost M.ht
  | false => exact M.moving_B_m

theorem hold_m : Measurable M.hold :=
  (measurable_const.mul M.period_m).neg.exp
theorem hold_pos (p:M.Path) : 0<M.hold p := exp_pos _
theorem hold_factor (c:ℝ) (p:M.Path) :
    M.allowance c p=M.hold p*exp (c*M.B p) := by
  cases cal <;> simp [allowance,hold,strength,sub_eq_add_neg,exp_add,mul_comm]

theorem allowance_pos (c:ℝ) (p:M.Path) : 0<M.allowance c p := by
  rw [M.hold_factor];exact mul_pos (M.hold_pos p) (exp_pos _)
theorem allowance_m (c:ℝ) : Measurable (M.allowance c) := by
  rw [show M.allowance c=fun p=>M.hold p*exp (c*M.B p) from funext (M.hold_factor c)]
  exact M.hold_m.mul (measurable_const.mul M.B_m).exp
theorem price_m (P:Power) : Measurable (M.price P) := by
  have a:Measurable M.size:=by
    cases cal with
    | true => exact measurable_const.add M.B_m
    | false => exact M.size_moving_m
  exact measurable_const.mul (a.pow_const P.n)
theorem toll_m (P : Power) (c : ℝ) : Measurable (M.toll P c) :=
  (M.allowance_m c).ennreal_ofReal.mul (M.price_m P).ennreal_ofReal

theorem toll_finite (P : Power) (c : ℝ) (p : M.Path) : M.toll P c p≠⊤ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

theorem radial_cost (P : Power) (c : ℝ) :
    ∃ D : ℝ,0≤D ∧ ∀ v w : State,
      (∫⁻ p,ENNReal.ofReal ((profile v).f (p.val 0)*(profile w).f (p.val M.T))*M.toll P c p ∂M.law)
        ≤ ENNReal.ofReal (‖v‖*(D*‖w‖)) := by
  cases cal with
  | false =>
    obtain ⟨D,d,b⟩:=M.radial_reserve P c 0 M.barrier.property
    refine ⟨D,d,fun v w=>?_⟩
    have e:=b (profile v) (profile w)
    rw [profile_norm,profile_norm] at e
    refine le_trans (lintegral_mono fun p=>le_of_eq ?_) e
    rw [toll,←mul_assoc,←ENNReal.ofReal_mul
      (mul_nonneg ((profile v).nn _) ((profile w).nn _)),radialMajor,Gap.observations,ledger,
      zero_mul,add_zero]
    rfl
  | true =>
    have pp : 0≤(P.n:ℝ)+|c| := by positivity
    obtain ⟨D,h,b⟩:=all_endpoints (scale M.E.cost pp) M.ht
    refine ⟨P.c*D,mul_nonneg P.nn h.le,?_⟩
    intro v w
    let G:=profile v
    let F:=profile w
    let g:=volumeTerm (scale M.E.cost pp).V G.f F.f (T:=M.T)
    calc
      _ ≤ ∫⁻ p,g p*ENNReal.ofReal P.c ∂M.law := by
        apply lintegral_mono
        intro p
        have a:=G.nn (p.val 0)
        have z:=F.nn (p.val M.T)
        have t:=M.size_nn p
        have q:=P.nn
        change ENNReal.ofReal (G.f (p.val 0)*F.f (p.val M.T))*M.toll P c p≤_
        rw [toll,show M.allowance c p=exp (c*M.B p) from rfl,pay,price,←ENNReal.ofReal_mul (exp_pos _).le,←ENNReal.ofReal_mul (mul_nonneg a z)]
        dsimp only [g,volumeTerm]
        rw [show neutralRadialOccupation (scale M.E.cost pp).V p=_ from occupy_scale M.E.cost pp p,
          ←ENNReal.ofReal_mul (mul_nonneg (mul_nonneg a (exp_nonneg _)) z)]
        apply ENNReal.ofReal_le_ofReal
        have r := mul_le_mul_of_nonneg_left (poly_bound P.n c (M.B_nonneg p)) (mul_nonneg (mul_nonneg a z) q)
        simp only [size,if_true]
        change _ ≤ G.f (p.val 0)*exp (((P.n:ℝ)+|c|)*M.B p)*F.f (p.val M.T)*P.c
        linarith only [r]
      _ ≤ _ := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        apply (mul_le_mul' (b G F) le_rfl).trans_eq
        unfold G F
        rw [profile_norm,profile_norm,←ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

theorem total_cost (P : Power) (c : ℝ) :
    ∃ D : ℝ,0≤D ∧ ∀ v w : State,
      (∫⁻ q,M.mass v w q*M.toll P c q.1 ∂M.geometry) ≤ ENNReal.ofReal (‖v‖*(D*‖w‖)) := by
  obtain ⟨D,d,h⟩:=M.radial_cost P c
  refine ⟨D,d,fun v w=>?_⟩
  have m : Measurable (fun q : M.History=>M.mass v w q*M.toll P c q.1) :=
    (M.mass_m v w).mul ((M.toll_m P c).comp measurable_fst)
  rw [M.integrate_geo m]
  apply le_trans _ (h v w)
  apply lintegral_mono_ae
  filter_upwards [M.mass_cost v w] with p hp
  refine le_trans ?_ ((lintegral_const (μ:=noise) _).trans (by rw [measure_univ,mul_one])).le
  apply lintegral_mono
  intro z
  change (∫⁻ θ,M.mass v w (M.plant p z θ)*M.toll P c p ∂haar)≤_
  rw [lintegral_mul_const' _ _ (M.toll_finite P c p)]
  exact mul_le_mul' (hp z) le_rfl

end Model

end UV.OpticalMoment
