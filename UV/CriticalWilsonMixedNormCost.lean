import UV.CriticalWilsonMixedNormMarked

/-! Scaling the charged marks uses the moment of order k h of the line readout. The price is independent of the radial depth, width and real charge. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.CriticalWilson.MixedNorm

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.BoundedHop
open UV.WilsonCharge ProbabilityTheory
open UV.HeatLinkMaxwell UV.ContinueCurvatureGaussian UV.ResumeCurvatureRawBounds
open UV.NextCurvatureLaw UV.HeatLinkGround UV.ContinueCurvatureModes UV.ResumeCurvatureRawIdentity
open UV.RelativeSoft.FlatPhoton
open scoped NNReal
local notation "V" => OSFourSpace
local notation "μ₄" => commonGaussian 4
variable (D : ChordFrame) {r σ : ℝ} (hr : 0<r) (r1 : r≤1) (hs : 0<σ) (s : ℝ)
variable {p : ℝ} (hp : 1 ≤ p)
open UV.RelativeSoft.Chord UV.CellSpectrum
variable (k : ℕ) (e m : ℝ) (X : Sample) (x z : V) (i j : Fin 4)

def markPrice (D : ChordFrame) (s : ℝ) (k : ℕ) (p : ℝ) :=
  price (k+1)*(fieldPrice D s * √((k:ℝ)*p))^k

theorem mark_nn : 0 ≤ markPrice D s k p :=
  mul_nonneg (price_pos _).le (pow_nonneg (mul_nonneg (field_pos _ _).le (sqrt_nonneg _)) _)

include hr r1 hp hs in
theorem marked_cap (hk : 1≤k) :
    LiftCap p σ (ENNReal.ofReal (markPrice D s k p*σ^k/r^k)) (marks D s r σ k) := by
  refine ⟨marks_meas D hr s k,fun x z => ?_⟩
  have kp := one_le_mul_of_one_le_of_one_le (show (1:ℝ) ≤ k by exact_mod_cast hk) hp
  have p0 := zero_lt_one.trans_le hp
  have c := ((ray_cap D hr r1 s kp x z).nat (n:=k)).mul
    (ENNReal.ofReal (price (k+1)*σ^k*shell σ z)) p0.le
  have pn := price_pos (k+1)
  have sn := shell_pos hs z
  have n := mark_nn D s (p:=p) k
  apply c.upper _ p0.le
  rw [← ENNReal.ofReal_pow (field_nn D hr s),←ENNReal.ofReal_mul (by positivity),
    ←ENNReal.ofReal_mul (by positivity)]
  apply le_of_eq
  congr 1
  rw [markPrice,fieldBound,div_pow]
  ring


end UV.CriticalWilson.MixedNorm
