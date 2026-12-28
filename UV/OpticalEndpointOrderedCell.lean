import UV.OpticalEndpointHopResult
import UV.ContinueTwoBandSwitchedDeterminant

/-! The position fundamental cell is dual to the same spatial lattice as the marked Fourier coefficients. The heat standard parameter is time dependent. -/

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


abbrev LiftIndex := ℤ × ℤ × ℤ
def period (i:Fin 3) := 2*π/M.δ i
theorem period_pos (i:Fin 3) : 0<M.period i := div_pos (by positivity) (M.spacings _)
def cell := twoBandTorusCell (M.period 0) (M.period 1) (M.period 2)
theorem cell_m : MeasurableSet M.cell := twoBand_torus_cell_measurable ..
abbrev cellLaw := (volume:Measure Spatial).restrict M.cell
abbrev boxLaw := M.slab.prod M.cellLaw
instance cell_finite : IsFiniteMeasure M.cellLaw := by
  apply isFiniteMeasure_restrict.mpr
  have a:M.cell ⊆ Metric.closedBall (0:Spatial) (M.period 0+M.period 1+M.period 2) := by
    intro x h
    simpa only [Metric.mem_closedBall,dist_zero_right] using twoBand_torus_cell_norm h
  exact ne_top_of_le_ne_top (isCompact_closedBall _ _).measure_lt_top.ne (measure_mono a)

def cover (k:LiftIndex) := repairTorusMomentum (M.period 0) (M.period 1) (M.period 2) k
theorem cover_neg (k:LiftIndex) : M.cover (-k)= -M.cover k := by
  ext i
  fin_cases i <;> simp [cover,repairTorusMomentum]

def spread (r:ℝ) := √M.κ*M.pulse r
theorem spread_pos {r:ℝ} (h:0<r) : 0<M.spread r :=
  mul_pos (sqrt_pos.mpr M.hk) (M.pulse_pos h)
theorem spread_sq (r:ℝ) : M.spread r^2=M.κ*M.pulse r^2 := by
  rw [spread,mul_pow,sq_sqrt M.hk.le]

theorem heat_scale {σ u:ℝ} (hu:0<u) (h:u≤1) (z:Spatial) :
    twoBandDisplacementDensity (σ*u) z≤u⁻¹^3*twoBandDisplacementDensity σ z := by
  have a:(u^2)^(3/2:ℝ)=u^3 := by
    rw [←Real.rpow_natCast_mul hu.le,show ((2:ℕ):ℝ)*(3/2)=((3:ℕ):ℝ) by norm_num,
      Real.rpow_natCast]
  have e:4*(σ*u)^2≤4*σ^2 := by
    rw [mul_pow,←mul_assoc]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hu.le h)
  have b:(4*σ^2)⁻¹≤(4*(σ*u)^2)⁻¹ := by
    by_cases f:σ=0
    · simp [f]
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity) e
  unfold twoBandDisplacementDensity
  rw [mul_pow,←mul_assoc (4*π),Real.mul_rpow (by positivity) (by positivity),a,
    mul_inv_rev,inv_pow,←mul_assoc (u^3)⁻¹]
  rw [mul_pow] at b
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right b (sq_nonneg _)))

theorem spread_control {r:ℝ} (hr:r∈Ioc (0:ℝ) 1) (z:Spatial) :
    twoBandDisplacementDensity (M.spread r) z≤M.E.rate r*twoBandDisplacementDensity (√M.κ) z := by
  have k:(M.pulse r)⁻¹^3≤M.E.rate r:=M.price_power hr 3 (by
    have a:=mul_nonneg (Nat.cast_nonneg (α:=ℝ) M.E.b) M.E.ha.le
    norm_num [Exponents.detPower];linarith)
  exact (heat_scale (M.pulse_pos hr.1) (M.comparison hr).2.2 z).trans
    (mul_le_mul_of_nonneg_right k (by unfold twoBandDisplacementDensity;positivity))

end Model

end UV.OpticalMoment
