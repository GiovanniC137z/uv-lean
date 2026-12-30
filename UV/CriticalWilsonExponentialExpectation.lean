import UV.CriticalWilsonExponentialYoung

/-! Averaging the original density. All constants are uniform in an arbitrary L²-bounded family of probe factors. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.CriticalWilson.Exponential

set_option maxHeartbeats 220000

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


def price (T : ℕ → ℝ) (M : ℝ) (n : ℕ) :=
  exp 1 * (|T (n*2)| + |M|) + (|T (n*4)| + |M|) + 1

theorem price_pos (T : ℕ → ℝ) (M : ℝ) (n : ℕ) : 0 < price T M n := by
  unfold price
  positivity

def envelope (U : Sample → ℝ) (J : Sample → ℂ) (n : ℕ) (x : ℝ) (E : Set Sample) (X : Sample) :=
  majorant (U X ^ n) ‖J X‖ x + exp (3*x) * E.indicator (1 : Sample → ℝ) X

theorem expected {T : ℕ → ℝ} {M x : ℝ} {U : Sample → ℝ} {J : Sample → ℂ} {E : Set Sample}
    (a : Budget T U) (b : Insert J) (j : amount J ≤ M) (n : ℕ) (m : MeasurableSet E)
    (p : μ₄ E ≤ ENNReal.ofReal (exp (-(4*x)))) :
    Integrable (envelope U J n x E) μ₄ ∧
      (∫ X, envelope U J n x E X ∂μ₄) ≤ price T M n * exp (-x) := by
  obtain ⟨i,d⟩ := a.weight b n
  have f := a.integ (n*4)
  have g : Integrable (E.indicator (1 : Sample → ℝ)) μ₄ :=
    (integrable_const (1:ℝ)).indicator m
  have s : (μ₄).real E ≤ exp (-(4*x)) := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) p
  have q : exp (3*x)*(μ₄).real E ≤ exp (-x) := by
    apply (mul_le_mul_of_nonneg_left s (exp_pos _).le).trans_eq
    rw [← exp_add]
    congr 1;ring
  have l : Integrable (fun X => U X^(n*4) + ‖J X‖^2) μ₄ := f.add b.square
  have u : Integrable (fun X => exp 1*(U X^n*‖J X‖) + (U X^(n*4)+‖J X‖^2)) μ₄ :=
    (i.const_mul (exp 1)).add l
  unfold envelope majorant
  simp only [← pow_mul]
  refine ⟨(u.const_mul (exp (-x))).add (g.const_mul (exp (3*x))),?_⟩
  rw [integral_add (u.const_mul (exp (-x))) (g.const_mul (exp (3*x))),integral_const_mul,integral_const_mul,
    integral_indicator_one m,integral_add (i.const_mul (exp 1)) l,integral_const_mul,
    integral_add f b.square]
  have hb := j.trans (le_abs_self _)
  have h := (a.bound (n*4)).trans (le_abs_self _)
  rw [price,mul_comm _ (exp (-x)),mul_add (exp (-x)) _ 1,mul_one]
  apply add_le_add _ q
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (d.trans (add_le_add le_rfl hb)) (exp_pos _).le)
    (add_le_add h hb)) (exp_pos _).le


end UV.CriticalWilson.Exponential
