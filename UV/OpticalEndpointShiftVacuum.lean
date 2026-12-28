import UV.OpticalEndpointShiftStrict
import UV.OpticalEndpointShiftTrace
import UV.OpticalEndpointShiftIdentify
import UV.OpticalEndpointHopPhysical

/-! Zero electric order uses the same scalar heat hop at depth X. The readout exponent does not occur in this determinant. Use the neutral occupation estimate for the scalar power 3/2. -/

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
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


variable (hb:M.E.b=0)

def freeExponent (hb:M.E.b=0) : Exponents where
  b:=M.E.b
  slots:=M.E.slots
  α:=M.E.α
  γ:=M.E.α/2
  ha:=M.E.ha
  hg:=half_pos M.E.ha
  close:=le_rfl
  sub:=by
    have h:M.E.α=1:=M.E.sub
    norm_num [hb,h]

def windingScalar : Model where
  E:=M.freeExponent hb
  m:=M.m
  g:=M.g
  T:=M.T
  κ:=M.κ
  a:=1
  δ:=M.δ
  d:=M.d
  hm:=M.hm
  ht:=M.ht
  hk:=M.hk
  ha:=zero_lt_one
  hd:=M.hd
  gap:=M.gap

theorem same_shifted_product (q:M.History) (l:ℤ) :
    (M.windingScalar hb).stock l 1 q=M.unscaled.relative 1 q.1 (M.shift l q) := rfl

variable (D:BundleGap)
def windVac (k:D.Sector) (v w:RadialL2) (q:M.History) :=
  (exp (-(energy*M.T)):ℂ)*(M.windingScalar hb).twistedForm
      (D.freq k.val) D.jump 1 (radial_state v) (radial_state w) q

theorem windVac_identity (k:D.Sector) (v w:RadialL2) :
    ∀ᵐ q ∂M.geometry,M.windVac hb D k v w q=
     (exp (-(energy*M.T)):ℂ)*(M.winding (D.freq k.val) q*
       (conj (read v (q.1.val 0))*M.unscaled.relative 1 q.1 (M.shift D.jump q)*
         read w (q.1.val M.T))) := by
  filter_upwards [M.radial_at v 0,M.radial_at w M.T] with q hv hw
  change (exp (-(energy*M.T)):ℂ)*(M.winding (D.freq k.val) q*
    (conj (radial_state v (M.endAt 0 q))*(M.windingScalar hb).stock D.jump 1 q*
      radial_state w (M.endAt M.T q)))=_
  rw [hv,hw,M.same_shifted_product]

theorem windVac_bound : D.BoundedFibres (M.windVac hb D) M.geometry := by
  let J:=M.windingScalar hb
  obtain ⟨C,c,b⟩:=J.amplitude_bound D.jump 1
  let a:=exp (-(energy*M.T))
  have h:a>0:=exp_pos _
  refine ⟨fun k v w=>measurable_const.mul (J.twisted_meas _ _ _ _ _),a*C,mul_nonneg h.le c,?_⟩
  intro k v w
  obtain ⟨_,_,i⟩:=J.twisted_bound (D.freq k.val) D.jump 1
  refine ⟨(i (radial_state v) (radial_state w)).1.const_mul (a:ℂ),?_⟩
  change (∫ q,‖(a:ℂ)*J.twistedForm (D.freq k.val) D.jump 1
    (radial_state v) (radial_state w) q‖ ∂J.geometry)≤_
  simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg h.le,J.twisted_norm,integral_const_mul]
  apply (mul_le_mul_of_nonneg_left (b (radial_state v) (radial_state w)).2 h.le).trans_eq
  rw [radial_state_norm,radial_state_norm]
  ring

theorem windVac_positive (k:D.Sector) (v:RadialL2) :
    let z:=∫ q,M.windVac hb D k v v q ∂M.geometry
    0≤z.re ∧ z.im=0 ∧ (v≠0 → 0<z.re) := by
  let J:=M.windingScalar hb
  let j:=D.freq k.val
  dsimp only [windVac]
  rw [integral_const_mul,Complex.re_ofReal_mul,Complex.im_ofReal_mul]
  refine ⟨mul_nonneg (exp_nonneg _) (J.wind_nn j D.jump 1 (radial_state v)),
    mul_eq_zero_of_right _ (J.wind_comparison j D.jump 1 (radial_state v)).2.2,fun hv=>?_⟩
  have a:radial_state v≠0:=norm_pos_iff.mp (by rw [radial_state_norm];exact norm_pos_iff.mpr hv)
  exact mul_pos (exp_pos _) (J.wind_strict j D.jump 1 a).1

end Model

end UV.OpticalMoment
