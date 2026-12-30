import UV.LocalFinishPort
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The forward A4 pushforward (t,Y) ↦ (t,tY) on its full time interval.
The negative exponent when n=3 is retained. -/
noncomputable section
namespace UV.ForwardDensity
open MeasureTheory Set Real
abbrev V := EuclideanSpace ℝ (Fin 3)
def f (n : ℕ) (g : V → ℝ) (tx : ℝ × V) :=
  (n:ℝ)*tx.1^((n:ℝ)-4)*g (tx.1⁻¹ • tx.2)

def law := (volume.restrict (Ioo (0:ℝ) 1)).prod (volume : Measure V)

variable {n : ℕ} {g : V → ℝ} {t : ℝ}

theorem test (n : ℕ) (g h : V → ℝ) (ht : 0<t) :
    (∫ x, f n g (t,x)*h x) =
    (n:ℝ)*t^((n:ℝ)-1)*(∫ y,g y*h (t • y)) := by
  have hs := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure V)
    (fun y => g y*h (t • y)) ht.le
  simp only [smul_inv_smul₀ ht.ne',finrank_euclideanSpace_fin,smul_eq_mul] at hs
  simp only [f,mul_assoc]
  rw [integral_const_mul,integral_const_mul,hs]
  have he : t^((n:ℝ)-4)*t^3=t^((n:ℝ)-1) := by
    rw [←rpow_natCast t 3,←rpow_add ht]
    congr 1
    push_cast
    ring
  rw [←he]
  ring

theorem square (n : ℕ) (g : V → ℝ) (ht : 0<t) :
    (∫ x,f n g (t,x)^2) =
    (n:ℝ)^2*t^(2*(n:ℝ)-5)*(∫ y,g y^2) := by
  have hs := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure V)
    (fun y => g y^2) ht.le
  simp only [finrank_euclideanSpace_fin,smul_eq_mul] at hs
  simp only [f,mul_pow]
  rw [integral_const_mul,hs]
  have he : (t^((n:ℝ)-4))^2*t^3=t^(2*(n:ℝ)-5) := by
    rw [←rpow_natCast (t^((n:ℝ)-4)) 2,←rpow_mul ht.le,←rpow_natCast t 3,←rpow_add ht]
    congr 1
    push_cast
    ring
  rw [←he]
  ring

end UV.ForwardDensity
