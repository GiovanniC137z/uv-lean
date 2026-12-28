import UV.OpticalEndpointThermal

/-! The bounds on a finite graph are polynomials in the same path cost. Record an explicit coefficient and degree, separately from the determinant. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

structure Power where
  c : ℝ
  nn : 0≤c
  n : ℕ

namespace Power

def const (c : ℝ) (h : 0≤c) : Power := ⟨c,h,0⟩
def linear (c : ℝ) (h : 0≤c) : Power := ⟨c,h,1⟩
def unit : Power := const 1 zero_le_one
def inc : Power := linear 1 zero_le_one
def times (P Q : Power) : Power := ⟨P.c*Q.c,mul_nonneg P.nn Q.nn,P.n+Q.n⟩
def cover (P Q : Power) : Power := ⟨P.c+Q.c,add_nonneg P.nn Q.nn,P.n+Q.n⟩
def raise (P : Power) (m : ℕ) : Power := ⟨P.c^m,pow_nonneg P.nn _,P.n*m⟩

end Power

namespace Model
variable (M : Model) (P Q : Power) (p : M.Path)

def price := P.c*M.size p^P.n
def pay := ENNReal.ofReal (M.price P p)

theorem size_nn : 0≤M.size p := zero_le_one.trans (M.size_one p)
theorem price_nn : 0≤M.price P p := mul_nonneg P.nn (pow_nonneg (M.size_nn p) _)
theorem price_times : M.price (P.times Q) p=M.price P p*M.price Q p := by
  simp only [price,Power.times,pow_add]
  ring
theorem pay_times : M.pay (P.times Q) p=M.pay P p*M.pay Q p := by
  rw [pay,M.price_times,ENNReal.ofReal_mul (M.price_nn P p)]
  rfl
theorem pay_raise (n : ℕ) : M.pay (P.raise n) p=M.pay P p^n := by
  rw [pay,pay,←ENNReal.ofReal_pow (M.price_nn P p)]
  simp only [price,Power.raise,pow_mul,mul_pow]
theorem pay_one : M.pay Power.unit p=1 := by simp [pay,price,Power.unit,Power.const]
theorem pay_const {c : ℝ} {h : 0≤c} :
    M.pay (Power.const c h) p=ENNReal.ofReal c := by simp [pay,price,Power.const]
theorem pay_linear {c : ℝ} {h : 0≤c} :
    M.pay (Power.linear c h) p=ENNReal.ofReal (c*M.size p) := by simp [pay,price,Power.linear]
theorem pay_inc : M.pay Power.inc p=ENNReal.ofReal (M.size p) := by
  simp [Power.inc,M.pay_linear]

theorem pay_cover :
    M.pay P p≤M.pay (P.cover Q) p ∧ M.pay Q p≤M.pay (P.cover Q) p := by
  constructor
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul (le_add_of_nonneg_right Q.nn)
      (pow_le_pow_right₀ (M.size_one p) (Nat.le_add_right P.n Q.n))
      (pow_nonneg (M.size_nn p) _) (add_nonneg P.nn Q.nn))
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul (le_add_of_nonneg_left P.nn)
      (pow_le_pow_right₀ (M.size_one p) (Nat.le_add_left Q.n P.n))
      (pow_nonneg (M.size_nn p) _) (add_nonneg P.nn Q.nn))

def tariff (t : ℝ) := M.pay P p*ENNReal.ofReal (M.demand p t)
theorem tariff_m : Measurable (M.tariff P p) :=
  measurable_const.mul (M.demand_m p).ennreal_ofReal
theorem tariff_cost :
    (∫⁻ t,M.tariff P p t ∂M.slab)≤M.pay (P.times Power.inc) p := by
  unfold tariff
  rw [lintegral_const_mul _ (M.demand_m p).ennreal_ofReal,M.demand_total,pay_times,pay_inc]
  exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left zero_le_one))

end Model

end UV.OpticalMoment
