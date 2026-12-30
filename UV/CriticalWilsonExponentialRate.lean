import UV.CriticalWilsonResults
import UV.CriticalWilsonMixedNormException
import UV.CriticalWilsonMixedNormTranslation

/-! Balance the Fourier cost against the Gaussian tail at the very same power of the radial coordinate. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.CriticalWilson.Exponential

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.BoundedHop
open UV.WilsonCharge ProbabilityTheory
open UV.HeatLinkMaxwell UV.ContinueCurvatureGaussian UV.ResumeCurvatureRawBounds
open UV.NextCurvatureLaw UV.HeatLinkGround UV.ContinueCurvatureModes UV.ResumeCurvatureRawIdentity
open UV.RelativeSoft.FlatPhoton
open scoped NNReal
local notation "V" => OSFourSpace
local notation "μ₄" => commonGaussian 4
open UV.CellSpectrum UV.ChargeGrowth UV.HeatLinkDeterminant
open UV.CriticalWilson.Chords UV.CriticalWilson.MixedNorm
attribute [local instance] Measure.Subtype.measureSpace
variable (B : Chords) {l : ℕ} (v w : Fin l → SpinSpace B.D.basis)
variable {K ρ ε : ℝ}

def rate (α ρ : ℝ) := gain α 0 ρ / 3

theorem rate_pos (a : 0 ≤ ρ) (h : 0 < 7*B.α-6+4*ρ) : 0 < rate B.α ρ := by
  obtain ⟨ε,p,b⟩ := B.feasible a h
  apply div_pos (lt_of_lt_of_le b _) (by norm_num)
  unfold gain power
  gcongr

theorem quartic : rate 1 0 = 1/3 := by norm_num [rate,gain,power]

def liftRadius (r γ : ℝ) := 2*r^(-γ/2)

theorem lift_two {γ : ℝ} (g : 0 < γ) (t : DepthPoint) : 2 ≤ liftRadius t.val γ := by
  have h := rpow_le_rpow_of_exponent_ge t.property.1 t.property.2
    (show -γ/2 ≤ 0 by linarith)
  rw [Real.rpow_zero] at h
  exact le_mul_of_one_le_right (by norm_num) h

theorem lift_sq {r : ℝ} (hr : 0<r) (γ : ℝ) : liftRadius r γ ^ 2 = 4*r^(-γ) := by
  rw [liftRadius,mul_pow,←Real.rpow_mul_natCast hr.le]
  norm_num

theorem lift_cost {r : ℝ} (hr : 0<r) (γ : ℝ) :
    (2*liftRadius r γ)^4 * r^(3*γ) = 256*r^γ := by
  rw [liftRadius,←mul_assoc,mul_pow,← Real.rpow_mul_natCast hr.le,
    mul_assoc,← Real.rpow_add hr]
  push_cast
  ring_nf

theorem scale_ramp {r σ k : ℝ} (hr : 0<r) (hs : 0<σ) (hk : 0≤k) :
    scale r σ k ≤ σ⁻¹ + k*ramp r σ := by
  unfold scale ramp
  rw [one_div]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  have a := Real.sq_sqrt (show 0 ≤ σ/r^3 by positivity)
  have d : (r⁻¹)^2 + σ/r^3 ≤ (r⁻¹ + √(σ/r^3))^2 := by
    nlinarith only [a,show 0 ≤ r⁻¹ * √(σ/r^3) by positivity]
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left d (sq_nonneg k))).trans
  rw [← mul_pow]
  nlinarith only [show 0 ≤ σ⁻¹*(k*(r⁻¹ + √(σ/r^3))) by positivity]

theorem scale_radius (t : DepthPoint) (k : 0≤K) (ρ : ℝ) :
    scale t.val (B.σ t) (K*t.val^ρ) ≤ 2*radiusAt K 1 t.val B.α 0 ρ := by
  have p := t.property.1
  have h := B.charge_radius (ε:=0) (ρ:=ρ) t k le_rfl
    (e:=K*t.val^ρ) (le_of_eq (abs_of_nonneg (by positivity)))
  rw [Real.rpow_zero,div_one,mul_one,abs_of_nonneg (by positivity)] at h
  have a : 0 ≤ ramp t.val (B.σ t) := by unfold ramp; positivity
  apply (scale_ramp p (B.pos t) (by positivity)).trans
  rw [two_mul]
  exact add_le_add (B.width_radius t k le_rfl)
    (by linarith only [h,show 0 ≤ K*t.val^ρ*ramp t.val (B.σ t) by positivity])


end UV.CriticalWilson.Exponential
