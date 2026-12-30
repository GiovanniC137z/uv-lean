import UV.CircleHorizontalAction
import Mathlib.Analysis.Fourier.AddCircle

/-! The two neutral-to-neutral words, with literal circle multiplication and
the Fourier projectors. The radial fibre can itself be an L² space. -/
noncomputable section
open MeasureTheory Real Filter
namespace UV.CircleAction

abbrev Angle := AddCircle ((2:ℝ)*π)
private instance : Fact (0 < (2:ℝ)*π) := ⟨by positivity⟩

theorem character_coe (j : ℤ) (θ : ℝ) : fourier j (θ : Angle) = character j θ := by
  rw [fourier_coe_apply,character]
  congr 1
  push_cast
  have hp : (π:ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  field_simp

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

def mode (j : ℤ) (v : H) (x : Angle) := fourier j x • v
def shift (q : ℤ) (ψ : Angle → H) (x : Angle) := fourier q x • ψ x
def coeff (ψ : Angle → H) (j : ℤ) :=
  ∫ x, fourier (-j) x • ψ x ∂AddCircle.haarAddCircle

def project (j : ℤ) (ψ : Angle → H) := mode j (coeff ψ j)

omit [CompleteSpace H] in
theorem coefficient_congr {ψ φ : Angle → H}
    (h : ψ =ᵐ[AddCircle.haarAddCircle] φ) (j : ℤ) :
    coeff ψ j = coeff φ j := by
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]

omit [CompleteSpace H] in
theorem mark (q j : ℤ) (v : H) : shift q (mode j v) = mode (j+q) v := by
  ext x
  simp only [shift,mode,smul_smul,fourier_add,mul_comm]

theorem exact_mode (j : ℤ) (v : H) : coeff (mode j v) j = v := by
  simp only [coeff,mode,smul_smul,← fourier_add,neg_add_cancel,fourier_zero,one_smul]
  simp

omit [CompleteSpace H] in
theorem shift_project (q j : ℤ) (ψ : Angle → H) :
    shift q (project j ψ) = project (j+q) (shift q ψ) := by
  rw [project,project,mark]
  apply congrArg (mode _)
  unfold coeff shift
  simp only [smul_smul,← fourier_add,show -(j+q)+q = -j by omega]

/-- At fixed time, T acts by the radial heat operator A j on each
angular summand. The projections after propagation remove all dependence
on the representative of that image. -/
theorem neutral_words (q : ℤ) (T : (Angle → H) → Angle → H) (A : ℤ → H → H)
    (sector : ∀ j v, T (mode j v) =ᵐ[AddCircle.haarAddCircle] mode j (A j v))
    (ψ : Angle → H) :
    project 0 (shift (-q) (T (shift q (project 0 ψ)))) =
      mode 0 (A q (coeff ψ 0)) ∧
    project 0 (T (shift (-q) (shift q (project 0 ψ)))) =
      mode 0 (A 0 (coeff ψ 0)) := by
  let v := coeff ψ 0
  have shifted : shift (-q) (T (mode q v)) =ᵐ[AddCircle.haarAddCircle] mode 0 (A q v) := by
    have e : shift (-q) (mode q (A q v)) = mode 0 (A q v) := by rw [mark,add_neg_cancel]
    rw [← e]
    filter_upwards [sector q v] with x hx
    simp only [shift,hx]
  change project 0 (shift (-q) (T (shift q (mode 0 v)))) = mode 0 (A q v) ∧
    project 0 (T (shift (-q) (shift q (mode 0 v)))) = mode 0 (A 0 v)
  rw [mark,zero_add,mark,add_neg_cancel,project,project,
    coefficient_congr shifted,coefficient_congr (sector 0 v),exact_mode,exact_mode]
  exact ⟨rfl,rfl⟩

theorem neutral_blocks (q : ℤ) (T : (Angle → H) → Angle → H) (A : ℤ → H → H)
    (sector : ∀ j v, T (mode j v) =ᵐ[AddCircle.haarAddCircle] mode j (A j v))
    (v : H) :
    project 0 (shift (-q) (T (shift q (project 0 (mode 0 v))))) = mode 0 (A q v) ∧
    project 0 (T (shift (-q) (shift q (project 0 (mode 0 v))))) = mode 0 (A 0 v) := by
  simpa only [exact_mode] using neutral_words q T A sector (mode 0 v)

end UV.CircleAction
