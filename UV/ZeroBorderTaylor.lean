import UV.ZeroDetTaylor
import UV.HeatLinkSourceOrders

/-! Purely finite charge algebra on each compression. The interaction
has no degree-zero mark and all multiplicities come from the existing
signed permutation and ordered-chain expansion. -/

noncomputable section
open Matrix Polynomial UV.HeatLinkMarks.ElectricOrders
open scoped ContDiff
namespace UV.CellSpectrum

theorem matches_const (c : ℂ) (n : ℕ) : Matches n (fun _ => c) (C c) := by
  have h (k : ℕ) := polynomial_response (C c) k
  exact ⟨contDiff_const,fun k _ => by simpa only [eval_C] using h k⟩

theorem matches_origin {f : ℝ → ℂ} {p : ℂ[X]} {n : ℕ}
    (hf : ContDiff ℝ ∞ f) (h : ∀ q, q < n → p.coeff q = response f (q+1)) :
    Matches n f (C (f 0) + X*p) := by
  refine ⟨hf,?_⟩
  rintro (_|q) hk
  · simp [response]
  · rw [coeff_add,coeff_C,coeff_X_mul,h q (Nat.lt_of_succ_le hk)]
    simp

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def markPoly (A : ℝ → Matrix I I ℂ) (n : ℕ) : Matrix I I ℂ[X] :=
  fun i j => ∑ q ∈ Finset.range n, monomial q (response (fun t => A t i j) (q+1))

omit [Fintype I] [DecidableEq I] in
theorem mark_coeff (A : ℝ → Matrix I I ℂ) (n q : ℕ) (hq : q < n) (i j : I) :
    (markPoly A n i j).coeff q = response (fun t => A t i j) (q+1) := by
  simp [markPoly,Polynomial.finset_sum_coeff,coeff_monomial,Finset.mem_range.mpr hq]

def finiteWords (A : ℝ → Matrix I I ℂ) (U : Matrix J I ℂ) (V : Matrix I J ℂ) (n : ℕ) :=
  let B := (C : ℂ →+* ℂ[X]).mapMatrix (A 0)⁻¹
  ∑ k ∈ Finset.range (n+1),
    (words (B * markPoly A n) (U.map C) (B * V.map C) k).coeff (n-k)

theorem bordered_order (A : ℝ → Matrix I I ℂ) (U : Matrix J I ℂ) (V : Matrix I J ℂ)
    (h : ∀ i j, ContDiff ℝ ∞ (fun t => A t i j)) (hu : IsUnit (A 0)) (n : ℕ) :
    response (fun t => (Matrix.fromBlocks (A t) V (-U) 0).det) n =
      (A 0).det * finiteWords A U V n := by
  let B := (C : ℂ →+* ℂ[X]).mapMatrix (A 0)⁻¹
  have he : (C : ℂ →+* ℂ[X]).mapMatrix (A 0) * B = 1 := by
    unfold B
    rw [← map_mul,Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu),map_one]
  refine Eq.trans ?_ (free_bordered_order (A 0) B (markPoly A n)
    (U.map C) (V.map C) n he)
  apply determinant_response
  rintro (i|i) (j|j)
  · exact matches_origin (h i j) (fun q hq => mark_coeff A n q hq i j)
  · exact matches_const (V i j) n
  · change Matches n (fun _ => -U i j) (-(C (U i j)))
    rw [← map_neg]
    exact matches_const _ _
  · change Matches n (fun _ => 0) 0
    simpa only [map_zero] using matches_const 0 n

end UV.CellSpectrum