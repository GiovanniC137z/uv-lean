import UV.CompletionBorderedOrderedCoefficients
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.RingTheory.PowerSeries.Trunc

/-! Electric coefficients of the finite spinor Berezin integral. Factoring
one electric variable out of each interaction bounds the number of visits
at fixed degree, independently of the number of retained carrier modes. -/
noncomputable section
open Finset Polynomial Matrix
namespace UV.HeatLinkMarks
namespace ElectricOrders

variable {I E : Type*} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]

private theorem map_bordered {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (A : Matrix I I R) (U : Matrix E I R) (V : Matrix I E R) :
    (Polynomial.mapRingHom f).mapMatrix (UV.FormalBordered.borderedPolynomial A U V) =
      UV.FormalBordered.borderedPolynomial (f.mapMatrix A) (U.map f) (V.map f) := by
  ext i j : 1
  cases i <;> cases j <;>
    simp [UV.FormalBordered.borderedPolynomial,UV.FormalBordered.affinePolynomial,RingHom.mapMatrix_apply,
      Matrix.map_apply,Matrix.smul_apply,Matrix.one_apply,apply_ite]

/-- Every closed permutation and every endpoint permutation appears with
its determinant sign. The endpoints already include the terminal free
propagator. The integer k counts positively marked visits. -/
def words (A : Matrix I I ℂ[X]) (U : Matrix E I ℂ[X]) (V : Matrix I E ℂ[X]) (k : ℕ) : ℂ[X] :=
  ∑ p ∈ antidiagonal k,
    (C (p.1.factorial:ℂ)⁻¹ * ∑ q : Fin p.1 → I, ∑ τ : Equiv.Perm (Fin p.1),
      C ((Equiv.Perm.sign τ : ℤ):ℂ) * ∏ i,A (q (τ i)) (q i)) *
    (∑ σ : Equiv.Perm E, C ((Equiv.Perm.sign σ : ℤ):ℂ) *
      ∑ len ∈ finsuppAntidiag (univ : Finset E) p.2, ∏ i,
        ∑ q : Fin (len i+1) → I,
          U (σ i) (q 0) * (∏ v : Fin (len i), (-A) (q v.castSucc) (q v.succ)) * V (q (Fin.last (len i))) i)

theorem visit_coefficient (A : Matrix I I ℂ[X]) (U : Matrix E I ℂ[X]) (V : Matrix I E ℂ[X]) (k : ℕ) :
    ((UV.FormalBordered.borderedPolynomial A U V).det).coeff k=words A U V k := by
  apply Polynomial.funext
  intro z
  let f := Polynomial.evalRingHom z
  have h := UV.FormalBordered.bordered_polynomial_closed_permutation_coefficient
    (f.mapMatrix A) (U.map f) (V.map f) k
  simp_rw [UV.FormalBordered.matrix_power_open_paths] at h
  have transform : f (((UV.FormalBordered.borderedPolynomial A U V).det).coeff k) =
      ((UV.FormalBordered.borderedPolynomial (f.mapMatrix A) (U.map f) (V.map f)).det).coeff k := by
    rw [←Polynomial.coeff_map,←map_bordered f A U V,←RingHom.map_det]
    rfl
  change f _=f _
  rw [transform,h]
  have constant (c : ℂ) : f (C c)=c := Polynomial.eval_C
  simp only [words,map_sum,map_mul,map_prod,constant,RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.neg_apply,map_neg]

private theorem diagonal_coeff (P : (ℂ[X])[X]) (n : ℕ) :
    (P.eval X).coeff n = ∑ k ∈ range (n+1), (P.coeff k).coeff (n-k) := by
  rw [Polynomial.eval_eq_sum,Polynomial.sum,Polynomial.finset_sum_coeff]
  classical
  let s := P.support ∪ range (n+1)
  calc
    _ = ∑ k ∈ s, ((P.coeff k)*X^k).coeff n := by
      apply Finset.sum_subset (subset_union_left)
      intro k _ hk
      simp [Polynomial.notMem_support_iff.mp hk]
    _ = ∑ k ∈ s, if k≤n then (P.coeff k).coeff (n-k) else 0 := by
      apply sum_congr rfl
      intro k _
      rw [Polynomial.coeff_mul_X_pow']
    _ = _ := by
      rw [←Finset.sum_filter]
      have eq : s.filter (fun k => k≤n)= range (n+1) := by
        ext k
        simp [s,Nat.lt_succ_iff]
        exact Or.inr
      rw [eq]

/-- Coefficient of the actual bordered determinant of I+e A(e), at
any electric order. There is one charged free normalization, before
all open minor and photon probes. This identity uses no inverse at
nonzero charge and does not depend on the carrier cutoff dimension. -/
theorem bordered_electric_order (A : Matrix I I ℂ[X]) (U : Matrix E I ℂ[X]) (V : Matrix I E ℂ[X]) (n : ℕ) :
    ((Matrix.fromBlocks (1+(X:ℂ[X]) • A) V (-U) 0).det).coeff n =
      ∑ k ∈ range (n+1), (words A U V k).coeff (n-k) := by
  rw [←UV.FormalBordered.bordered_polynomial_det_eval,diagonal_coeff]
  simp_rw [visit_coefficient]

/-- Factor the physical zeroth-order matrix out of a bordered determinant. -/
theorem free_bordered_order (F : Matrix I I ℂ) (B K : Matrix I I ℂ[X])
    (U : Matrix E I ℂ[X]) (V : Matrix I E ℂ[X]) (n : ℕ)
    (h : (C:ℂ→+*ℂ[X]).mapMatrix F * B=1) :
    (Matrix.fromBlocks (C.mapMatrix F+(X:ℂ[X]) • K) V (-U) 0).det.coeff n =
      F.det * ∑ k∈range (n+1),(words (B*K) U (B*V) k).coeff (n-k) := by
  let f := (C:ℂ→+*ℂ[X]).mapMatrix F
  let P := Matrix.fromBlocks f (0 : Matrix I E ℂ[X]) (0 : Matrix E I ℂ[X]) 1
  have inv : f*B=1 := h
  have factor : P*(Matrix.fromBlocks (1+(X:ℂ[X]) • (B*K)) (B*V) (-U) 0) =
      Matrix.fromBlocks (f+(X:ℂ[X]) • K) V (-U) 0 := by
    simp [P,Matrix.fromBlocks_multiply,mul_add,←Matrix.mul_assoc,inv]
  have de : P.det=C F.det := by
    change (Matrix.fromBlocks f 0 0 (1:Matrix E E ℂ[X])).det=_
    rw [Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,mul_one]
    exact (RingHom.map_det (C:ℂ→+*ℂ[X]) F).symm
  change (Matrix.fromBlocks (f+(X:ℂ[X]) • K) V (-U) 0).det.coeff n=_
  rw [←factor,Matrix.det_mul,de,coeff_C_mul,bordered_electric_order]

theorem distribute_orders {V : Type*} [Fintype V] [DecidableEq V] (a : V→ℂ[X]) (n : ℕ) :
    (∏ i,a i).coeff n=∑ o∈finsuppAntidiag (univ : Finset V) n,∏ i,(a i).coeff (o i) := by
  have eq := map_prod (Polynomial.coeToPowerSeries.ringHom : ℂ[X]→+*PowerSeries ℂ) a univ
  rw [←Polynomial.coeff_coe]
  change PowerSeries.coeff n (Polynomial.coeToPowerSeries.ringHom (∏ i,a i))=_
  rw [eq,PowerSeries.coeff_prod]
  simp only [Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coeff_coe]

end ElectricOrders
end UV.HeatLinkMarks
