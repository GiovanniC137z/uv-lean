import UV.OpticalStateTraceDivision

/-! Continuity of the normalized coefficients at any nonzero limiting vacuum. The proof uses finite-order recursions only. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.OpticalMoment.StateTrace

set_option maxHeartbeats 1500000

open UV.WilsonForm.AngularVacuum UV.ThermalPair.Duhamel UV.OpticalMoment.Model
open scoped ComplexInnerProductSpace

open UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed UV.MovingChargedDepth
open Product CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open UV.FixedShell (Coeff)
open UV.FixedShell.Coeff

variable {I : Type} {f : Filter I}
  {A D : ℕ → Coeff} {a g : I → ℕ → Coeff}

theorem solve_limit {B : ℕ → ℕ → Coeff} {b : I → ℕ → ℕ → Coeff}
    (u : ∀ n, Tendsto (fun i => sum (a i n)) f (𝓝 (sum (A n))))
    (v : ∀ n j, Tendsto (fun i => sum (b i n j)) f (𝓝 (sum (B n j)))) (n : ℕ) :
    Tendsto (fun i => sum (solve (a i) (b i) n)) f (𝓝 (sum (solve A B n))) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    simp only [solve_value _ _ n]
    refine (u n).add ?_
    exact tendsto_finset_sum _ (fun j _ => (v n j.val).mul (ih j.val j.isLt))

theorem division_limit (nz : sum (D 0) ≠ 0)
    (u : ∀ n, Tendsto (fun i => sum (a i n)) f (𝓝 (sum (A n))))
    (v : ∀ n, Tendsto (fun i => sum (g i n)) f (𝓝 (sum (D n)))) (n : ℕ) :
    Tendsto (fun i => sum (quotient (sum (g i 0)) (a i) (g i) n)) f
      (𝓝 (sum (quotient (sum (D 0)) A D n))) := by
  have w := (v 0).inv₀ nz
  unfold quotient
  apply solve_limit
  · intro j
    simp only [sum_scale]
    exact w.mul (u j)
  intro j k
  simp only [sum_scale]
  exact w.neg.mul (v (j-k))

theorem log_limit (nz : sum (D 0) ≠ 0)
    (v : ∀ n, Tendsto (fun i => sum (g i n)) f (𝓝 (sum (D n)))) (n : ℕ) :
    Tendsto (fun i => sum (logarithm (g i) n)) f (𝓝 (sum (logarithm D n))) := by
  simp only [logarithm,sum_scale]
  refine Tendsto.const_mul _ (division_limit nz ?_ v n)
  intro j
  simp only [derivative,sum_scale]
  exact Tendsto.const_mul _ (v (j+1))

end UV.OpticalMoment.StateTrace
