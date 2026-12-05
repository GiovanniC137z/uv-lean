import UV.WilsonReplica
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.Roots

/-! Coefficient of a labelled Wick graph in the formal logarithm. In
`(Z−1)^k` each of the k ordered copies has to be occupied, and every
photon pair has to stay in its own copy. This counts onto colorings of
connected components. -/
noncomputable section
namespace UV.WilsonReplica
open Finset Polynomial
open scoped Classical BigOperators

variable {A Q : Type*} [Fintype A] [Fintype Q]

def ontoCount (A : Type*) [Fintype A] (n : ℕ) :=
  Nat.card {f : A → Fin n // Function.Surjective f}

private def imageFiber [DecidableEq Q] (S : Finset Q) :
    {f : A → Q // Finset.univ.image f = S} ≃ {f : A → S // Function.Surjective f} where
  toFun := fun ⟨f,hf⟩ => ⟨fun a => ⟨f a, by rw [← hf]; exact Finset.mem_image_of_mem _ (mem_univ a)⟩, by
    rintro ⟨v,hv⟩
    rw [← hf, mem_image] at hv
    obtain ⟨a,_,rfl⟩ := hv
    exact ⟨a,rfl⟩⟩
  invFun f := ⟨fun a => (f.val a : Q), by
    ext q
    constructor
    · intro h
      obtain ⟨a,_,rfl⟩ := mem_image.mp h
      exact (f.val a).property
    · intro h
      obtain ⟨a,ha⟩ := f.property ⟨q,h⟩
      exact mem_image.mpr ⟨a,mem_univ _,congrArg Subtype.val ha⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def ontoEquiv {Q' : Type*} (e : Q ≃ Q') :
    {f : A → Q // Function.Surjective f} ≃ {g : A → Q' // Function.Surjective g} where
  toFun f := ⟨e ∘ f.val,e.surjective.comp f.property⟩
  invFun f := ⟨e.symm ∘ f.val,e.symm.surjective.comp f.property⟩
  left_inv f := by ext a; simp
  right_inv f := by ext a; simp

private theorem onto_large (n : ℕ) (hn : Fintype.card A < n) : ontoCount A n = 0 := by
  letI : IsEmpty {f : A → Fin n // Function.Surjective f} :=
    ⟨fun f => (not_le_of_gt hn) (Fintype.card_fin n ▸ Fintype.card_le_of_surjective f.val f.property)⟩
  simp [ontoCount]

/-- Count replica allocations first by their image, then by its size. -/
theorem count_by_occupied (q : ℕ) : q ^ Fintype.card A =
    ∑ k ∈ range (Fintype.card A+1), q.choose k * ontoCount A k := by
  classical
  let img := fun f : A → Fin q => Finset.univ.image f
  have hs (S : Finset (Fin q)) : Fintype.card {f : A → Fin q // img f = S} = ontoCount A S.card := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card {f : A → Fin q // univ.image f = S} = Nat.card {f : A → Fin S.card // Function.Surjective f}
    exact Nat.card_congr ((imageFiber (A:=A) S).trans (ontoEquiv (A:=A) (Fintype.equivFinOfCardEq (α:=↥S) (Fintype.card_coe S))))
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv img)
  simp only [Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin] at h
  simp_rw [hs] at h
  have hq := Finset.sum_powerset_apply_card (ontoCount A) (x:=(Finset.univ : Finset (Fin q)))
  simp only [powerset_univ,card_univ,Fintype.card_fin,smul_eq_mul] at hq
  rw [← h, hq]
  by_cases hle : q ≤ Fintype.card A
  · apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hle))
    intro i _ hi
    rw [Nat.choose_eq_zero_of_lt (by simpa using hi),zero_mul]
  · symm
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_of_not_ge hle)))
    intro i _ hi
    rw [onto_large i (by simpa using hi),mul_zero]

private def binomPoly (k : ℕ) : ℚ[X] := C (k.factorial : ℚ)⁻¹ * descPochhammer ℚ k

private theorem binom_eval (k q : ℕ) : (binomPoly k).eval (q : ℚ) = q.choose k := by
  simp only [binomPoly,eval_mul,eval_C,descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  field_simp

private theorem binom_linear (k : ℕ) :
    (binomPoly (k+1)).coeff 1 = (-1:ℚ)^k / (k+1:ℚ) := by
  have hd : (descPochhammer ℚ (k+1)).coeff 1 = (-1:ℚ)^k * k.factorial := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [descPochhammer_succ_right, mul_sub,coeff_sub,coeff_mul_X,
        ← C_eq_natCast,coeff_mul_C,ih,coeff_zero_eq_eval_zero,descPochhammer_ne_zero_eval_zero ℚ (Nat.succ_ne_zero _)]
      simp [Nat.factorial_succ, pow_succ]
      ring
  rw [binomPoly,coeff_C_mul,hd,Nat.factorial_succ,Nat.cast_mul]
  push_cast
  field_simp

/-- Insert the ordinary coefficients of log(1+x). Each connected
graph has coefficient one and each disconnected graph cancels. -/
theorem ordered_log_weight :
    (∑ j ∈ range (Fintype.card A), (-1:ℚ)^j/(j+1:ℚ) * ontoCount A (j+1)) =
      if Fintype.card A = 1 then 1 else 0 := by
  let n := Fintype.card A
  have h : (X:ℚ[X])^n = ∑ k ∈ range (n+1), C (ontoCount A k : ℚ) * binomPoly k := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R:=ℚ))).mono
    rintro x ⟨q,rfl⟩
    change _ = _
    simp only [eval_pow,eval_X,eval_finset_sum,eval_mul,eval_C,binom_eval]
    exact_mod_cast (count_by_occupied (A:=A) q).trans (Finset.sum_congr rfl fun _ _ => Nat.mul_comm _ _)
  have h1 := congrArg (fun P : ℚ[X] => P.coeff 1) h
  simp only [finset_sum_coeff,coeff_C_mul] at h1
  rw [Finset.sum_range_succ', show (binomPoly 0).coeff 1 = 0 by simp [binomPoly,coeff_one],mul_zero,add_zero] at h1
  simp_rw [binom_linear] at h1
  simpa only [coeff_X_pow,eq_comm (a:=1), mul_comm] using h1.symm

end UV.WilsonReplica
