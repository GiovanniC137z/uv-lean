import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! The exact finite-regulator Feynman parameter identity. Nonvanishing is
proved from the common nonzero imaginary part. A real Lorentz quadratic-form
calculation then supplies the source's shifted denominator literally. -/

noncomputable section
open MeasureTheory Set
open scoped Topology

namespace UV

def feynmanAffineDenominator (A B : ℂ) (x : ℝ) : ℂ :=
  (1 - (x : ℂ)) * A + (x : ℂ) * B

theorem feynman_parameter_primitive_hasDerivAt {A B : ℂ} (hA : A ≠ 0)
    {x : ℝ} (hx : feynmanAffineDenominator A B x ≠ 0) :
    HasDerivAt (fun y : ℝ => (y : ℂ) / (A * feynmanAffineDenominator A B y))
      (1 / (feynmanAffineDenominator A B x) ^ 2) x := by
  have hc : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  have hd : HasDerivAt (feynmanAffineDenominator A B) (-A + B) x := by
    convert ((hc.const_sub 1).mul_const A).add (hc.mul_const B) using 1
    simp
  have hh := hc.div (hd.const_mul A) (mul_ne_zero hA hx)
  convert hh using 1
  dsimp only [feynmanAffineDenominator]
  field_simp [hA, hx]
  ring

/-- Exact complex Feynman parameterization on a nonvanishing affine segment;
no limiting interchange is involved. -/
theorem feynman_parameter_identity {A B : ℂ}
    (hseg : ∀ x ∈ Icc (0 : ℝ) 1, feynmanAffineDenominator A B x ≠ 0) :
    (∫ x : ℝ in (0 : ℝ)..1, 1 / (feynmanAffineDenominator A B x) ^ 2) =
      1 / (A * B) := by
  have hA : A ≠ 0 := by simpa [feynmanAffineDenominator] using hseg 0 ⟨le_rfl, zero_le_one⟩
  have hcont : ContinuousOn (fun x : ℝ => 1 / (feynmanAffineDenominator A B x) ^ 2)
      (Icc 0 1) := by
    apply continuousOn_const.div
    · unfold feynmanAffineDenominator
      fun_prop
    · exact fun x hx => pow_ne_zero 2 (hseg x hx)
  have hi : IntervalIntegrable (fun x : ℝ => 1 / (feynmanAffineDenominator A B x) ^ 2)
      volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le zero_le_one] using hcont
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx =>
    feynman_parameter_primitive_hasDerivAt hA
      (hseg x (by simpa only [uIcc_of_le zero_le_one] using hx))) hi
  simpa [feynmanAffineDenominator] using hh

theorem feynman_same_imaginary_segment {u v ε x : ℝ} (hε : ε ≠ 0) :
    feynmanAffineDenominator ((u : ℂ) + Complex.I * ε)
      ((v : ℂ) + Complex.I * ε) x ≠ 0 := by
  intro hz
  have hi : (feynmanAffineDenominator ((u : ℂ) + Complex.I * ε)
      ((v : ℂ) + Complex.I * ε) x).im = ε := by
    simp [feynmanAffineDenominator, Complex.mul_im]
    ring
  have he := congrArg Complex.im hz
  rw [hi, Complex.zero_im] at he
  exact hε he

theorem feynman_parameter_same_prescription (u v : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    (∫ x : ℝ in (0 : ℝ)..1,
      1 / (feynmanAffineDenominator ((u : ℂ) + Complex.I * ε)
        ((v : ℂ) + Complex.I * ε) x) ^ 2) =
      1 / (((u : ℂ) + Complex.I * ε) * ((v : ℂ) + Complex.I * ε)) :=
  feynman_parameter_identity (fun _ _ => feynman_same_imaginary_segment hε)

/-- The retained four-dimensional Lorentz quadratic form. -/
def feynmanLorentzSquare (p : Fin 4 → ℝ) : ℝ :=
  p 0 ^ 2 - p 1 ^ 2 - p 2 ^ 2 - p 3 ^ 2

theorem feynman_lorentz_square_shift (k P : Fin 4 → ℝ) (x m : ℝ) :
    feynmanLorentzSquare (fun i => k i - x * P i) -
        (m ^ 2 - x * (1 - x) * feynmanLorentzSquare P) =
      (1 - x) * (feynmanLorentzSquare k - m ^ 2) +
        x * (feynmanLorentzSquare (fun i => P i - k i) - m ^ 2) := by
  unfold feynmanLorentzSquare
  ring

/-- The ordinary coefficient identity in each character of
`eq:exact-directed-Feynman-combination`, with its x-independent regulator. -/
theorem exact_finite_regulator_feynman_combination (k P : Fin 4 → ℝ) (m : ℝ)
    {ε : ℝ} (hε : ε ≠ 0) :
    1 / ((((feynmanLorentzSquare k - m ^ 2 : ℝ) : ℂ) + Complex.I * ε) *
      (((feynmanLorentzSquare (fun i => P i - k i) - m ^ 2 : ℝ) : ℂ) + Complex.I * ε)) =
      ∫ x : ℝ in (0 : ℝ)..1,
        1 / ((((feynmanLorentzSquare (fun i => k i - x * P i) -
          (m ^ 2 - x * (1 - x) * feynmanLorentzSquare P) : ℝ) : ℂ) +
            Complex.I * ε) ^ 2) := by
  rw [← feynman_parameter_same_prescription _ _ hε]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [feynman_lorentz_square_shift]
  push_cast
  unfold feynmanAffineDenominator
  congr 2
  ring

end UV
