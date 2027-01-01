import UV.RevisionOSJoint
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Full curvature contraction for a transverse spectral propagator on one
Euclidean readout plane. Both endpoints are smeared before contraction. -/
noncomputable section
namespace UV.CurvatureSmear
open Real Set MeasureTheory Finset
open scoped ENNReal ComplexConjugate

local notation "V" => OSFourSpace
local notation "I" => Fin 4

/-- At each mass s, the representative δ/(X+s) can differ from the transverse
one by any longitudinal term. -/
def cov (s h : ℝ) (Q : V) (i j : I) :=
  (if i=j then 1 else 0 : ℝ)/(‖Q‖^2+s) + h*Q i*Q j

def ff (s h : ℝ) (Q : V) (i j : I) :=
  Q i^2*cov s h Q j j - Q i*Q j*cov s h Q j i -
  Q j*Q i*cov s h Q i j + Q j^2*cov s h Q i i

theorem entry (s h : ℝ) (Q : V) (i j : I) :
    ff s h Q i j = (Q i^2+Q j^2-(if j=i then 2*Q i^2 else 0))/(‖Q‖^2+s) := by
  by_cases e : j=i
  · subst j; simp [ff]; ring
  · simp [ff,cov,e,Ne.symm e]; ring

theorem trace (s h : ℝ) (Q : V) :
    (∑ i : I, ∑ j : I, ff s h Q i j) = 6*‖Q‖^2/(‖Q‖^2+s) := by
  have hn : ∑ i : I, Q i^2 = ‖Q‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs]
  simp only [entry,div_eq_mul_inv,←sum_mul,sum_sub_distrib,sum_add_distrib,
    sum_ite_eq',Finset.mem_univ,if_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ←mul_sum,hn]
  ring

def smeared (A : V → ℂ) (s h : ℝ) (Q : V) :=
  (A Q * conj (A Q)).re * (∑ i : I, ∑ j : I, ff s h Q i j) / 4 / (2*π)^4

theorem smear (A : V → ℂ) (s h : ℝ) (Q : V) :
    smeared A s h Q = 3/2*(‖A Q‖^2*(‖Q‖^2/(‖Q‖^2+s))/(2*π)^4) := by
  rw [smeared,trace,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  ring

theorem integrated (ν : Measure ℝ) [SFinite ν] (A : V → ℂ) (ha : Measurable A)
    (h : V → ℝ → ℝ) :
    (∫⁻ Q, ∫⁻ s, ENNReal.ofReal (smeared A s (h Q s) Q) ∂ν) =
    ENNReal.ofReal (3/2) * ∫⁻ s, (∫⁻ Q, ENNReal.ofReal
      (‖A Q‖^2 * (‖Q‖^2/(‖Q‖^2+s))/(2*π)^4)) ∂ν := by
  simp_rw [smear,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤3/2),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  apply lintegral_lintegral_swap
  unfold Function.uncurry
  fun_prop

end UV.CurvatureSmear
