import UV.CliffordWard

noncomputable section
namespace UV.PairPlane
open MeasureTheory MeasureTheory.Measure Set Metric Real Filter
open scoped RealInnerProductSpace ENNReal Topology ComplexConjugate
variable {d : ℕ} {L t x : ℝ}

open Matrix
local notation "γ" => euclideanGamma

theorem gamma_sq (i : Fin 4) : γ i * γ i = 1 := by
  simpa [diracSlash_single] using diracSlash_sq (EuclideanSpace.single i 1)

theorem gamma_swap {i j : Fin 4} (h : i ≠ j) : γ i * γ j = -(γ j * γ i) := by
  apply eq_neg_of_add_eq_zero_left
  simpa [h] using euclideanGamma_clifford i j

theorem clifford_pair {i j : Fin 4} (h : i ≠ j) :
    ∑ k, γ k * (γ i * γ j) * γ k = 0 := by
  let P := γ i * γ j
  have he (k : Fin 4) : γ k * (γ i * γ j) * γ k =
      P - (if k=i then P+P else 0) - (if k=j then P+P else 0) := by
    unfold P
    by_cases hi : k = i
    · subst k
      rw [← mul_assoc,gamma_sq,one_mul,gamma_swap h.symm,if_pos rfl,if_neg h]
      abel
    by_cases hj : k = j
    · subst k
      rw [mul_assoc,mul_assoc (γ i),gamma_sq,mul_one,gamma_swap h.symm,if_neg hi,if_pos rfl]
      abel
    rw [← mul_assoc,gamma_swap hi,neg_mul,mul_assoc (γ i),gamma_swap hj,mul_neg,neg_neg,
      mul_assoc,mul_assoc (γ j),gamma_sq,mul_one,if_neg hi,if_neg hj]
    simp
  simp_rw [he,Finset.sum_sub_distrib]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  abel

def sigmaE (i j : Fin 4) := (Complex.I/2) • (γ i*γ j - γ j*γ i)
def pauli (κ m : ℝ) (F : Fin 4 → Fin 4 → ℝ) : DiracMatrix :=
  ((κ:ℂ)/(4*m)) • ∑ i, ∑ j, (F i j:ℂ) • sigmaE i j

theorem bivector (i j : Fin 4) : ∑ k, γ k * sigmaE i j * γ k = 0 := by
  by_cases h : i=j
  · subst j; simp [sigmaE]
  simp only [sigmaE,mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,←Finset.smul_sum,
    Finset.sum_sub_distrib,clifford_pair h,clifford_pair (Ne.symm h),sub_zero,smul_zero]

theorem pauli_contraction (κ m : ℝ) (F : Fin 4 → Fin 4 → ℝ) :
    ∑ k, γ k * pauli κ m F * γ k = 0 := by
  unfold pauli
  simp only [mul_smul_comm,smul_mul_assoc,Finset.mul_sum,Finset.sum_mul,←Finset.smul_sum]
  rw [Finset.sum_comm]
  apply smul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro i _
  rw [Finset.sum_comm]
  simp only [←Finset.smul_sum,bivector,smul_zero,Finset.sum_const_zero]

theorem trace_piece (P : DiracMatrix) (i : Fin 4) :
    trace ((P*γ i-γ i*P)^2) = 2*trace (P*(γ i*P*γ i))-2*trace (P^2) := by
  have he : trace (γ i*(P*(P*γ i))) = trace (P*P) := by
    rw [trace_mul_comm,←mul_assoc,mul_assoc (P*P),gamma_sq,mul_one]
  have hf : trace (γ i*(P*(γ i*P))) = trace (P*(γ i*(P*γ i))) := by
    rw [trace_mul_comm,mul_assoc,mul_assoc]
  have hg : γ i*(γ i*P) = P := by rw [←mul_assoc,gamma_sq,one_mul]
  simp only [sq,mul_sub,sub_mul,mul_assoc,hg,trace_sub,he,hf]
  ring

theorem pauli_trace (κ m : ℝ) (F : Fin 4 → Fin 4 → ℝ) :
    let P := pauli κ m F;
    -trace (P^2) - 1/4*(∑ i, trace ((P*γ i-γ i*P)^2)) = trace (P^2) := by
  intro P
  simp_rw [trace_piece]
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,← Matrix.trace_sum,←Finset.mul_sum,pauli_contraction]
  simp only [mul_zero,trace_zero,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat]
  ring

end UV.PairPlane
