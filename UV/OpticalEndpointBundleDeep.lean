import UV.OpticalEndpointBundleScalar

/-! Choosing three levels per dyadic radius step absorbs the whole high-frequency peak loss. The remaining estimate is polynomial in the level count, the time occupation and the path modulus. -/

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


open Hopping Hopping.Window Gap Magnetic

variable (p:M.Path) (hp:M.inside p) (h:Gap.envelope p≠⊤)

theorem row_time :
    (∑' k, ENNReal.ofReal (2*π) * ∫⁻ s,M.row p k s ∂M.slab)≤
      ENNReal.ofReal (2*π*M.AC*M.B p) := by
  rw [ENNReal.tsum_mul_left,←lintegral_tsum (fun k=>(M.row_m p k).aemeasurable),
    ENNReal.ofReal_mul (mul_nonneg (by positivity) M.AC_pos.le),
    ENNReal.ofReal_mul (q:=M.AC) (by positivity),mul_assoc,←M.demand_total,
    ←lintegral_const_mul _ (M.demand_m p).ennreal_ofReal]
  exact mul_le_mul' le_rfl (lintegral_mono_ae
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ hs=>M.row_sum p hs))


theorem scalar_sum (n:ℕ) :
    (∫⁻ z,M.deepScalar p hp h n z ∂photonLaw)≤
      ENNReal.ofReal (50*(n:ℝ)^2)*ENNReal.ofReal (2*π*M.AC*M.B p) +
        ENNReal.ofReal (M.topTail p n)*ENNReal.ofReal (2*M.AC*peak p) := by
  refine (lintegral_prod_le _).trans ?_
  rw [lintegral_count]
  refine (ENNReal.tsum_le_tsum (M.deep_row p hp h n)).trans ?_
  rw [ENNReal.tsum_add,ENNReal.tsum_mul_left,ENNReal.tsum_mul_left
    (a:=ENNReal.ofReal (M.topTail p n))]
  exact add_le_add (mul_le_mul' le_rfl (M.row_time p))
    (mul_le_mul' le_rfl (M.timeSlots.uniform_rows p))

include hp in
theorem peak_one : 1≤peak p :=
  (one_le_inv₀ (least_pos M.ht p)).mpr (M.tip_low p hp)

include hp in
theorem high_absorb (n:ℕ) (hn:peak p≤(2:ℝ)^n) :
    M.topTail p (3*n)*(2*M.AC*peak p)≤highC*M.T*(1+2*holder p)^2*(2*M.AC) := by
  have o:=M.peak_one p hp
  have z:=peak_pos M.ht p
  have y:=holder_nn p
  have a:=M.AC_pos
  have u:=M.ht
  have q:=high_nn
  have b:M.timeSlots.peakPrice p≤peak p*(1+2*holder p):=by
    unfold peakPrice
    nlinarith
  have l:(peak p)^3*(1/2:ℝ)^(3*n)≤1:=by
    rw [div_pow,one_pow,←div_eq_mul_one_div,div_le_one (by positivity),mul_comm 3 n,pow_mul]
    exact pow_le_pow_left₀ z.le hn 3
  rw [topTail]
  calc
    _≤highC*M.T*(peak p*(1+2*holder p))^2*(1/2:ℝ)^(3*n)*(2*M.AC*peak p):=by
      gcongr
      exact zero_le_one.trans (M.timeSlots.peakPrice_one p)
    _=highC*M.T*(1+2*holder p)^2*(2*M.AC)*((peak p)^3*(1/2:ℝ)^(3*n)):=by ring
    _≤_:=mul_le_of_le_one_right (by positivity) l

def scalarRate (n:ℕ):=50*((3*n:ℕ):ℝ)^2*(2*π*M.AC*M.B p)+
    highC*M.T*(1+2*holder p)^2*(2*M.AC)

theorem scalar_estimate (n:ℕ) (hn:peak p≤(2:ℝ)^n) :
    (∫⁻ z,M.deepScalar p hp h (3*n) z ∂photonLaw)≤ENNReal.ofReal (M.scalarRate p n) := by
  have a:=M.AC_pos
  have c:=M.B_nonneg p
  have u:=M.ht
  have q:=high_nn
  refine (M.scalar_sum p hp h (3*n)).trans ?_
  rw [scalarRate,ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_mul
    (by positivity),←ENNReal.ofReal_mul (M.topTail_nn p _)]
  exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal (M.high_absorb p hp n hn))

end Model

end UV.OpticalMoment
