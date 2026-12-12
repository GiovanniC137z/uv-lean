import UV.ContinueFiveBallOpticalHeat
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Data.List.OfFn

/-! Parity-paired logarithm with independent matrix flavors. Throughout,
roots of the characteristic polynomial are counted with algebraic
multiplicity. No commuting or normality hypothesis on a flavor matrix
is needed. -/
noncomputable section
open Set Complex Matrix Polynomial
open scoped Matrix ComplexConjugate
namespace UV.ParityFinish

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {n : ℕ}

/-- The strict matrix sign, tested on every nonzero flavor vector. -/
def Negative (A : Mat n) : Prop :=
  ∀ v : Fin n → ℂ, v ≠ 0 → (star v ⬝ᵥ (A *ᵥ v)).im < 0

def Positive (A : Mat n) : Prop :=
  ∀ v : Fin n → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ (A *ᵥ v)).im

theorem adjoint_positive (A : Mat n) (h : Negative A) : Positive Aᴴ := by
  intro v hv
  have he : star v ⬝ᵥ (Aᴴ *ᵥ v) = conj (star v ⬝ᵥ (A *ᵥ v)) := by
    simp only [dotProduct,mulVec,conjTranspose_apply,Pi.star_apply,starRingEnd_apply,
      star_sum,StarMul.star_mul,star_star]
    simp only [Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he,conj_im]
  exact neg_pos.mpr (h v hv)

def roots (f : Fin n → ℂ) : Multiset ℂ := List.ofFn f

private theorem enum_exists (m : Multiset ℂ) (hn : m.card = n) : ∃ f : Fin n → ℂ, roots f = m := by
  induction m using Quot.inductionOn with
  | _ l =>
    change l.length = n at hn
    subst n
    exact ⟨l.get, by simp [roots]⟩

theorem eigen_exists (A : Mat n) : ∃ f : Fin n → ℂ, roots f = A.charpoly.roots := by
  apply enum_exists
  simpa [Matrix.charpoly_natDegree_eq_dim] using
    (Polynomial.natDegree_eq_card_roots (IsAlgClosed.splits A.charpoly)).symm

def eigen (A : Mat n) := (eigen_exists A).choose

theorem roots_eigen (A : Mat n) : roots (eigen A) = A.charpoly.roots :=
  (eigen_exists A).choose_spec

theorem in_roots (A : Mat n) (i : Fin n) : eigen A i ∈ A.charpoly.roots := by
  rw [← roots_eigen]
  simp [roots]

theorem im_sign (A : Mat n) (i : Fin n) :
    (Negative A → (eigen A i).im < 0) ∧ (Positive A → 0 < (eigen A i).im) := by
  have hr := (Polynomial.mem_roots A.charpoly_monic.ne_zero).mp (in_roots A i)
  have he : Module.End.HasEigenvalue (Matrix.toLinAlgEquiv' A) (eigen A i) := by
    rw [Module.End.hasEigenvalue_iff_mem_spectrum, AlgEquiv.spectrum_eq, Matrix.mem_spectrum_iff_isRoot_charpoly]
    exact hr
  obtain ⟨v,hv⟩ := he.exists_hasEigenvector
  have hm : A *ᵥ v = eigen A i • v := hv.apply_eq_smul
  have hs : 0 < ∑ j, Complex.normSq (v j) := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hv.2
    exact Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _)
      ⟨j,Finset.mem_univ _,Complex.normSq_pos.mpr hj⟩
  have hi : (star v ⬝ᵥ (A *ᵥ v)).im = (eigen A i).im * ∑ j, Complex.normSq (v j) := by
    rw [hm, dotProduct_smul]
    have hx : star v ⬝ᵥ v = ((∑ j, Complex.normSq (v j):ℝ):ℂ) := by
      simp [dotProduct, Complex.conj_mul',Complex.normSq_eq_norm_sq]
    rw [hx,smul_eq_mul,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add]
  constructor
  · intro h
    have ht := h _ hv.2
    rw [hi] at ht
    exact neg_of_mul_neg_left ht hs.le
  · intro h
    have ht := h _ hv.2
    rw [hi] at ht
    exact pos_of_mul_pos_left ht hs.le

def traceLog (A : Mat n) : ℂ := ∑ i, Complex.log (eigen A i)

theorem trace_im (A : Mat n) : (traceLog A).im = ∑ i, Complex.arg (eigen A i) := by
  simp [traceLog,Complex.log_im]

theorem trace_pair_bound {A B : Mat n} (ha : Positive A) (hb : Negative B) :
    |(traceLog A).im+(traceLog B).im| ≤ n * Real.pi := by
  rw [trace_im,trace_im,← Finset.sum_add_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  have h (i) : |(eigen A i).arg+(eigen B i).arg| ≤ Real.pi := by
    have h₁ := Complex.arg_nonneg_iff.mpr ((im_sign A i).2 ha).le
    have h₂ := Complex.arg_neg_iff.mpr ((im_sign B i).1 hb)
    exact abs_le.mpr ⟨by linarith [Complex.neg_pi_lt_arg (eigen B i)],
      by linarith [Complex.arg_le_pi (eigen A i)]⟩
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)

theorem eval_roots (f : Fin n → ℂ) (z : ℂ) :
    ((roots f).map (fun a => z-a)).prod = ∏ i, (z-f i) := by
  change ((List.ofFn f).map (fun a => z-a)).prod = _
  rw [List.map_ofFn,List.prod_ofFn]
  rfl

theorem det_eq_iff (A : Mat n) (f : Fin n → ℂ) :
    (∀ z, (Matrix.scalar _ z - A).det = ∏ i, (z-f i)) ↔ roots f = A.charpoly.roots := by
  constructor
  · intro h
    have he : A.charpoly = ((roots f).map fun a => Polynomial.X - C a).prod := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply Set.infinite_univ.mono
      intro z _
      change Polynomial.eval z A.charpoly = _
      rw [Matrix.eval_charpoly,h,←eval_roots]
      simp [Polynomial.eval_multiset_prod,Multiset.map_map]
    rw [he,Polynomial.roots_multiset_prod_X_sub_C]
  · intro h z
    rw [← Matrix.eval_charpoly,Polynomial.eval_eq_prod_roots_sub_of_monic_of_splits_id
      A.charpoly_monic (IsAlgClosed.splits _), ←h,eval_roots]

end UV.ParityFinish
