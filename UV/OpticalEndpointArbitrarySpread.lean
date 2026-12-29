import UV.OpticalEndpointArbitraryWiden
import UV.OpticalEndpointOrderedEdge

/-! Separate one inverse width per derivative from the three inverse powers due to the lattice. The time integral will pay exactly 3+2b powers. -/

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


open AllStrength

def widenPrice := 8*|M.g| * (√M.κ)⁻¹^M.E.b
def spreadRate (r:ℝ) := M.widenPrice*(M.pulse r)⁻¹^M.E.b
theorem widen_nn : 0≤M.widenPrice := by unfold widenPrice;positivity
theorem spreadRate_nn (r:ℝ) : 0≤M.spreadRate r := by unfold spreadRate widenPrice pulse;positivity

theorem factor_width (r:ℝ) : M.spreadRate r=8*|M.g| * (M.spread r)⁻¹^M.E.b := by
  rw [spreadRate,widenPrice,spread,mul_inv,mul_pow,mul_assoc]

theorem wideImages :
    ∃ C:ℝ,0≤C ∧ ∀ r∈Ioc (0:ℝ) 1,∀ x∈M.cell,∀ y∈M.cell,
      M.images (2*M.spread r) x y≤C*(M.pulse r)⁻¹^3 := by
  let B:Model cal:={M with κ:=(2*√M.κ)^2,hk:=by have:=M.hk; positivity}
  obtain ⟨C,a,b⟩:=B.fixed_images
  refine ⟨C,a,fun r hr x hx y hy=>?_⟩
  have hb:M.images (2*√M.κ) x y≤C:=by
    have h:=b x hx y hy
    dsimp only [B] at h
    rwa [Real.sqrt_sq (by positivity:0≤2*√M.κ)] at h
  rw [mul_comm C]
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (by unfold pulse;positivity))
  change (∑' k,M.liftedDensity _ x y k)≤_*(∑' k,M.liftedDensity _ x y k)
  rw [←tsum_mul_left]
  refine (M.lifted_sum (mul_pos (by norm_num) (M.spread_pos hr.1)) x y).tsum_le_tsum
    (fun k=>?_) ((M.lifted_sum (mul_pos (by norm_num) (sqrt_pos.mpr M.hk)) x y).mul_left _)
  unfold liftedDensity spread
  rw [←mul_assoc]
  exact heat_scale (M.pulse_pos hr.1) (M.comparison hr).2.2 _

theorem spread_invoice {r:ℝ} (hr:r∈Ioc (0:ℝ) 1) :
    (M.pulse r)⁻¹^(3+2*M.E.b)≤M.E.rate r :=
  M.price_power hr _ (by
    simp only [Exponents.detPower,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    exact le_rfl)

end Model

end UV.OpticalMoment
