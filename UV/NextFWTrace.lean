import UV.LorentzCurrentTrace

/-! Spin trace of two massive, positive-energy external legs on one
carrier coefficient chart, with the Lorentz signature +−−−. -/
noncomputable section
namespace UV.SectorPlane.Elastic
open Matrix
open scoped Matrix
abbrev P4 := Fin 4 → ℝ
local notation "γ" => minkowskiGamma
local notation "G" => lorentzMetricDiagonal

def metric (i j : Fin 4) : ℂ := if i=j then G i else 0

private theorem anti (i j : Fin 4) :
    γ i * γ j + γ j * γ i = (2*metric i j) • (1:DiracMatrix) := by
  by_cases h : i=j
  · subst j
    simp [minkowskiGamma_square,metric,two_mul,add_smul]
  · simp [minkowskiGamma_anticomm h,metric,h]

private theorem slash_anti (p:P4) (i:Fin 4) :
    minkowskiSlash p * γ i + γ i * minkowskiSlash p = (2*(p i:ℂ)) • (1:DiracMatrix) := by
  simp only [minkowskiSlash,Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
    ←Finset.sum_add_distrib,←smul_add,anti,smul_smul]
  simp [metric]
  congr 1
  linear_combination (2*(p i:ℂ))*lorentzMetricDiagonal_square i

private theorem two_trace (p:P4) (i:Fin 4) :
    trace (minkowskiSlash p * γ i) = 4*(p i:ℂ) := by
  have h := congrArg trace (slash_anti p i)
  rw [trace_add,trace_mul_comm (γ i),trace_smul,trace_one] at h
  norm_num at h
  linear_combination h/2

private theorem three_gamma (i j k:Fin 4) : trace (γ i * γ j * γ k) = 0 := by
  obtain ⟨l,hi,hj,hk⟩ : ∃ l:Fin 4,l≠i ∧ l≠j ∧ l≠k := by
    by_cases h : i≠0 ∧ j≠0 ∧ k≠0
    · exact ⟨0,by omega⟩
    by_cases h' : i≠1 ∧ j≠1 ∧ k≠1
    · exact ⟨1,by omega⟩
    by_cases h'' : i≠2 ∧ j≠2 ∧ k≠2
    · exact ⟨2,by omega⟩
    exact ⟨3,by omega⟩
  have a := eq_neg_of_add_eq_zero_left (minkowskiGamma_anticomm hi)
  have b := eq_neg_of_add_eq_zero_left (minkowskiGamma_anticomm hj)
  have c := eq_neg_of_add_eq_zero_left (minkowskiGamma_anticomm hk)
  have h : γ l*(γ i * γ j * γ k) = -(γ i * γ j * γ k * γ l) := by
    rw [←mul_assoc,←mul_assoc,a,neg_mul,mul_assoc (γ i),b,mul_neg,neg_neg,
      ←mul_assoc,mul_assoc (γ i * γ j),c,mul_neg,mul_assoc (γ i * γ j)]
  have eq := trace_mul_comm (γ l) (γ i * γ j * γ k * γ l)
  rw [←mul_assoc,h,neg_mul,mul_assoc (γ i * γ j * γ k),minkowskiGamma_square,
    Matrix.mul_smul,Matrix.mul_one,trace_neg,trace_smul,smul_eq_mul] at eq
  have nz : G l≠0 := by simp [lorentzMetricDiagonal]; split <;> norm_num
  exact (mul_eq_zero.mp (show G l * trace (γ i * γ j * γ k)=0 by
    linear_combination -eq/2)).resolve_left nz

private theorem odd (p:P4) (i j:Fin 4) : trace (minkowskiSlash p * γ i * γ j) = 0 := by
  simp only [minkowskiSlash,Matrix.sum_mul,Matrix.smul_mul,trace_sum,trace_smul,
    three_gamma,smul_zero,Finset.sum_const_zero]

private theorem four_trace (p q:P4) (i j:Fin 4) :
    trace (minkowskiSlash p * γ i * minkowskiSlash q * γ j) =
      4*((p i:ℂ)*q j+p j*(q i:ℂ)-lorentzPairing p q * metric i j) := by
  let A := minkowskiSlash p
  let B := minkowskiSlash q
  have a : A * γ i = (2*(p i:ℂ)) • (1:DiracMatrix) - γ i * A :=
    eq_sub_of_add_eq (slash_anti p i)
  have b : γ j * γ i = (2*metric j i) • (1:DiracMatrix) - γ i * γ j :=
    eq_sub_of_add_eq (anti j i)
  have c : B * γ i = (2*(q i:ℂ)) • (1:DiracMatrix) - γ i * B :=
    eq_sub_of_add_eq (slash_anti q i)
  have h : trace (A*γ i*B*γ j) = trace (A*γ i*B*γ j) := rfl
  conv_rhs at h =>
    rw [a,sub_mul,sub_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.one_mul,
      trace_sub,trace_smul,smul_eq_mul,mul_assoc (γ i),mul_assoc (γ i),
      trace_mul_comm (γ i),mul_assoc (A*B),b,mul_sub,Matrix.mul_smul,Matrix.mul_one,
      trace_sub,trace_smul,smul_eq_mul,←mul_assoc,mul_assoc A B,c,mul_sub,Matrix.mul_smul,
      Matrix.mul_one,sub_mul,Matrix.smul_mul,←mul_assoc A,trace_sub,trace_smul,smul_eq_mul]
  have e : metric j i=metric i j := by by_cases h:i=j <;> simp [metric,h,Ne.symm]
  unfold A B at h
  rw [two_trace,two_trace,minkowskiSlash_trace_mul,e] at h
  push_cast at h
  linear_combination h/2

def spinTrace (m:ℝ) (p q:P4) (i j:Fin 4) :=
  trace ((minkowskiSlash p+(m:ℂ) • 1)*γ i*(minkowskiSlash q+(m:ℂ) • 1)*γ j)

theorem elastic_trace (m:ℝ) (p q:P4) (i j:Fin 4) :
    spinTrace m p q i j =
    4*((p i:ℂ)*q j + (p j:ℂ)*q i + ((m:ℂ)^2-lorentzPairing p q)*metric i j) := by
  simp only [spinTrace,add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
    Matrix.mul_one,trace_add,trace_smul,smul_eq_mul,four_trace,odd]
  rw [mul_assoc (γ i),trace_mul_comm (γ i),odd,minkowskiGamma_trace_mul]
  by_cases h:i=j <;> simp only [metric,h,if_true,if_false] <;> ring

end UV.SectorPlane.Elastic
