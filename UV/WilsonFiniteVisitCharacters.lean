import UV.WilsonFiniteVisitExpansion
import UV.ContinueWilsonGraphDepth

/-! Fourier probes of the finite-visit source. Each directed hop uses its
own translated incoming charged wave and the line integrals of all
incident modes. The four lengths are integrated once for the full word. -/

noncomputable section
namespace UV.WilsonCharge

open Finset Matrix MeasureTheory Set UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open scoped ContDiff

/-- The part of a spin entry independent of its positive history length.
The derivative part carries one inverse length, the Wilson part carries none. -/
def visitSpinCoefficient (j : Fin 4) (dir kinetic : Bool) (w : ℝ) (row col : Fin 4) : ℂ :=
  if kinetic then ((portSign dir : ℂ) / 2) * euclideanGamma j row col
  else -((w : ℂ) / 2) * (1 : DiracMatrix) row col

theorem visit_spin_length_expansion (j : Fin 4) (dir : Bool) (w h : ℝ) (row col : Fin 4) :
    wilsonVisitSpin j (portSign dir) h w row col =
      ∑ t : Bool, visitSpinCoefficient j dir t w row col /
        (h : ℂ) ^ (if t then 1 else 0 : ℕ) := by
  simp [wilsonVisitSpin, visitSpinCoefficient,
    Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv]
  ring

/-- After resolving the signed directions, every finite external Fourier
word enforces precisely its local momentum constraint. The incoming
translation and every same-visit contact appear in the residual term. -/
theorem finite_visit_segment_entries {V : Type} [Fintype V] [DecidableEq V]
    (n : V → ℕ) (q : (v : V) → Fin (n v) → TorusMode) (row col : V → TorusMode)
    (axis : V → Fin 4) (dir : V → Bool) (h : Fin 4 → ℝ) :
    let a := fun v => portSign (dir v) * h (axis v)
    (∏ v, sampleHop (row v) (col v) (axis v) (a v)
      (fun x => ∏ i, segmentCharacter (q v i) (axis v) (a v) x)) =
      if ∀ v, row v - col v = ∑ i, q v i then
        ∏ v, wilsonMarkCharacter (wilsonHopSign (dir v) * col v (axis v)) (h (axis v)) *
          ∏ i, wilsonSegmentMark (q v i (axis v)) (a v)
      else 0 := by
  classical
  intro a
  simp_rw [sampleHop_segment_projection]
  by_cases ok : ∀ v, row v - col v = ∑ i, q v i
  · rw [if_pos ok]
    apply prod_congr rfl
    intro v _
    rw [if_pos (ok v)]
    congr 1
    cases d : dir v <;> simp [a, d, portSign, wilsonHopSign, wilsonMarkCharacter]
  · rw [if_neg ok]
    obtain ⟨v, hv⟩ := not_forall.mp ok
    exact prod_eq_zero (mem_univ v) (if_neg hv)

/-- One common integral for all four directional readings, allowing
arbitrarily many zero axial marks on each of them. Every output term
has the Fourier offset of its own endpoint choices. -/
theorem finite_visit_four_length_integral (u : Fin 4 → ℝ → ℂ)
    (hu : ∀ j, ContDiff ℝ ∞ (u j)) (hs : ∀ j, Function.support (u j) ⊆ Icc (1 : ℝ) 2)
    (n b : Fin 4 → ℕ) (Q : Fin 4 → ℤ) (m : (j : Fin 4) → Fin (n j) → ℤ)
    (dir : (j : Fin 4) → Fin (n j) → Bool) :
    (∫ h : Fin 4 → ℝ, ∏ j, (u j (h j) / (h j : ℂ) ^ b j * wilsonMarkCharacter (Q j) (h j) *
      ∏ i, wilsonSegmentMark (m j i) ((wilsonHopSign (dir j i) : ℝ) * h j))
        ∂Measure.pi (fun _ : Fin 4 => volume)) =
      ∑ ends : (j : Fin 4) → Fin (n j) → Bool, ∏ j,
        (∏ i, wilsonMarkCoefficient (m j i) (dir j i) (ends j i)) *
          wilsonLengthCharacter
            (fun t : ℝ => u j t * (t : ℂ) ^ (∑ i, if m j i = 0 then 1 else 0 : ℕ) / (t : ℂ) ^ b j)
            (Q j + ∑ i, wilsonMarkFrequency (m j i) (dir j i) (ends j i)) := by
  rw [integral_fintype_prod_eq_prod
    (fun j t => u j t / (t : ℂ) ^ b j * wilsonMarkCharacter (Q j) t *
      ∏ i, wilsonSegmentMark (m j i) ((wilsonHopSign (dir j i) : ℝ) * t))]
  have axis (j : Fin 4) := wilson_length_marked_integral (hu j) (hs j) (m j) (dir j) 0 (b j) (Q j)
  simp only [pow_zero, mul_one, zero_add] at axis
  simp_rw [axis]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

end UV.WilsonCharge
