import Mathlib.Analysis.Calculus.Deriv.Star
import UV.CriticalWilsonLogBound

/-! First and second derivatives of the spectral deficit along an arbitrary twice differentiable skew curve. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.CriticalWilson.LogDeficit

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.WilsonCharge UV.CellSpectrum UV.HeatLinkMarks
open scoped ComplexInnerProductSpace NNReal
variable {I : Type}


theorem skew_path {f : ℝ → HSKernel I} {b : HSKernel I} {t : ℝ}
    (h : ∀ s, Skew (f s)) (d : HasDerivAt f b t) : Skew b := by
  apply skew_entries
  intro i j
  have v (i j : I) : HasDerivAt (fun s => f s (i,j)) (b (i,j)) t :=
    ((entryFunctional i j).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t d
  have p : (fun s => f s (i,j)) = fun s => -conj (f s (j,i)) := by
    funext s
    have z := congrArg (fun c : HSKernel I => c (i,j)) (h s).dag
    exact (neg_eq_iff_eq_neg.mpr (show conj (f s (j,i)) = -f s (i,j) from z)).symm
  have u := v i j
  rw [p] at u
  exact u.unique (v j i).star.neg

variable [DecidableEq I] {f u : ℝ → HSKernel I}

theorem curve (h : ∀ y, Skew (f y)) (d : ∀ y, HasDerivAt f (u y) y)
    {t : ℝ} {c : HSKernel I} (e : HasDerivAt u c t) :
    HasDerivAt (Q ∘ f) (fderiv ℝ Q (f t) (u t)) t ∧
    HasDerivAt (deriv (Q ∘ f)) (quadratic (f t) (u t) + fderiv ℝ Q (f t) c) t ∧
    |deriv (deriv (Q ∘ f)) t| ≤ 4*‖u t‖^2 + 2*√2*√(Q (f t))*‖c‖ := by
  have k (y) := skew_path h (d y)
  have kc := skew_path k e
  have z (y) : HasDerivAt (Q ∘ f) (fderiv ℝ Q (f y) (u y)) y :=
    (h y).differentiable.hasFDerivAt.comp_hasDerivAt y (d y)
  have v : HasDerivAt (deriv (Q ∘ f)) (quadratic (f t) (u t) + fderiv ℝ Q (f t) c) t := by
    rw [show deriv (Q ∘ f) = fun y => fderiv ℝ Q (f y) (u y) from funext fun y => (z y).deriv]
    exact motion h k (d t) e kc
  refine ⟨z t,v,?_⟩
  rw [v.deriv]
  obtain ⟨b,l⟩ := (h t).quadratic_range (u t)
  exact (abs_add_le ..).trans (add_le_add ((abs_of_nonneg b).trans_le l) ((h t).bound kc))


end UV.CriticalWilson.LogDeficit
