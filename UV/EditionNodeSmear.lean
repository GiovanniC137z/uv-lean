import UV.EditionNodeTrace
import Mathlib.MeasureTheory.Integral.Prod

/-! Smearing the two field strengths independently at one common fixed
radius, keeping the zero-displacement contact. -/
noncomputable section
namespace UV.CurvatureSmear
open Real Set MeasureTheory Finset
open scoped ENNReal ComplexConjugate InnerProductSpace
local notation "V" => OSFourSpace

def wave (Q y : V) := Complex.exp (Complex.I * (⟪Q,y⟫_ℝ:ℂ))
def amplitude (μ : Measure V) (Q : V) := ∫ y, wave Q y ∂μ

theorem measurable_amplitude (μ : Measure V) [IsFiniteMeasure μ] :
    Measurable (amplitude μ) := by
  have hc : Continuous (fun p : V × V => wave p.1 p.2) := by unfold wave; fun_prop
  exact hc.stronglyMeasurable.integral_prod_right'.measurable

def averaged (μ : Measure V) (Q : V) :=
  ∫ p : V × V, wave Q (p.1-p.2) ∂μ.prod μ

theorem independent (μ : Measure V) [IsFiniteMeasure μ] (Q : V) :
    averaged μ Q = amplitude μ Q * conj (amplitude μ Q) := by
  have hs (x y : V) : wave Q (x-y) = wave Q x * conj (wave Q y) := by
    unfold wave
    rw [←Complex.exp_conj,←Complex.exp_add,inner_sub_right]
    congr 1
    simp only [map_mul,Complex.conj_I,Complex.conj_ofReal,Complex.ofReal_sub]
    ring
  unfold averaged amplitude
  simp_rw [hs]
  rw [integral_prod_mul (wave Q) (fun y => conj (wave Q y)),integral_conj]

theorem complete (ν : Measure ℝ) [SFinite ν] (μ : Measure V) [IsFiniteMeasure μ]
    (h : V → ℝ → ℝ) :
    (∫⁻ Q, ∫⁻ s, ENNReal.ofReal ((averaged μ Q).re *
        (∑ i : Fin 4, ∑ j : Fin 4, ff s (h Q s) Q i j) / 4 / (2*π)^4) ∂ν) =
    ENNReal.ofReal (3/2) * ∫⁻ s, (∫⁻ Q, ENNReal.ofReal
      (‖amplitude μ Q‖^2 * (‖Q‖^2/(‖Q‖^2+s))/(2*π)^4)) ∂ν := by
  simp_rw [independent]
  exact integrated ν _ (measurable_amplitude μ) h

end UV.CurvatureSmear
