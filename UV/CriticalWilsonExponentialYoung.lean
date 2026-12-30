import UV.CriticalWilsonExponentialRate

/-! A fourth moment of the sample bound and only the stated second moment of the insertion suffice on the exceptional set. -/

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


theorem weighted_young (a b x : ℝ) :
    a*b ≤ Real.exp x * a^2 + Real.exp (-x) * b^2 := by
  have u := sq_nonneg (Real.exp (x/2)*a - Real.exp (-(x/2))*b)
  have v := mul_nonneg (exp_pos x).le (sq_nonneg a)
  have w := mul_nonneg (exp_pos (-x)).le (sq_nonneg b)
  rw [sub_sq,mul_pow,mul_pow,← exp_nat_mul,← exp_nat_mul,
    show (↑(2:ℕ):ℝ)*(x/2)=x by push_cast;ring,
    show (↑(2:ℕ):ℝ)* -(x/2)= -x by push_cast; ring,
    show 2*(exp (x/2)*a)*(exp (-(x/2))*b)=2*(exp (x/2)*exp (-(x/2)))*a*b by ring,
    ← exp_add,add_neg_cancel,Real.exp_zero] at u
  linarith

theorem rare_young (a b x : ℝ) :
    a*b ≤ exp (-x) * (a^4+b^2) + exp (3*x) := by
  have z := weighted_young (1:ℝ) (a^2) (2*x)
  rw [one_mul,one_pow,mul_one,← pow_mul, show (2:ℕ)*2=4 by decide] at z
  have d := mul_le_mul_of_nonneg_left z (exp_pos x).le
  rw [mul_add,← Real.exp_add,← mul_assoc,← Real.exp_add,
    show x+ -(2*x)= -x by ring, show x+2*x=3*x by ring] at d
  linarith only [d,weighted_young a b x]

def majorant (a b x : ℝ) := exp (-x)*(exp 1*(a*b) + (a^4+b^2))

theorem average_young {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (T : Set Sample) (X : Sample) :
    exp (-(if X ∈ T then (0:ℝ) else x-1)) * (a*b) ≤
      majorant a b x + exp (3*x) * T.indicator (1 : Sample → ℝ) X := by
  by_cases h : X ∈ T
  · rw [if_pos h,neg_zero,Real.exp_zero,one_mul,Set.indicator_of_mem h,Pi.one_apply,mul_one]
    apply (rare_young a b x).trans
    exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity))
      (exp_pos _).le) le_rfl
  rw [if_neg h,Set.indicator_of_notMem h,mul_zero,add_zero,show -(x-1) = -x + 1 by ring,
    Real.exp_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (exp_pos _).le


end UV.CriticalWilson.Exponential
