import UV.RegulatedDiracIdentity
import UV.CliffordWard

/-! The literal unit-vertex Lorentzian fermion current spin trace. Its
contracted two-particle value is derived from the explicit Clifford
matrices, before any phase-space normalization is inserted. -/
noncomputable section
open Matrix
open scoped BigOperators Matrix

namespace UV

def minkowskiGamma (μ : Fin 4) : DiracMatrix :=
  if μ=0 then euclideanGamma μ else Complex.I • euclideanGamma μ

def minkowskiSlash (p : Fin 4 → ℝ) : DiracMatrix :=
  ∑ μ, (lorentzMetricDiagonal μ * (p μ : ℂ)) • minkowskiGamma μ

def lorentzPairing (p q : Fin 4 → ℝ) : ℝ :=
  p 0*q 0-p 1*q 1-p 2*q 2-p 3*q 3

def unitVertexCurrentTensor (m : ℝ) (p q : Fin 4 → ℝ) (μ ν : Fin 4) : ℂ :=
  Matrix.trace (((minkowskiSlash p+(m : ℂ) • 1)*minkowskiGamma μ)*
    ((minkowskiSlash q-(m : ℂ) • 1)*minkowskiGamma ν))

theorem minkowskiGamma_trace (μ : Fin 4) : Matrix.trace (minkowskiGamma μ) = 0 := by
  fin_cases μ <;> norm_num [minkowskiGamma, euclideanGamma, Matrix.trace,
    Matrix.diag, Fin.sum_univ_succ]

theorem euclideanGamma_square (μ : Fin 4) : euclideanGamma μ*euclideanGamma μ=1 := by
  ext i j
  have h := congrArg (fun A : DiracMatrix => A i j) (euclideanGamma_clifford μ μ)
  simp only [ite_true, Matrix.add_apply, Matrix.smul_apply] at h
  linear_combination h/2

theorem minkowskiGamma_as_scale (μ : Fin 4) :
    minkowskiGamma μ = (if μ=0 then (1 : ℂ) else Complex.I) • euclideanGamma μ := by
  by_cases h : μ=0 <;> simp [minkowskiGamma,h]

theorem lorentzMetricDiagonal_square (μ : Fin 4) : lorentzMetricDiagonal μ*lorentzMetricDiagonal μ=1 := by
  by_cases h : μ=0 <;> simp [lorentzMetricDiagonal,h]

theorem minkowskiGamma_square (μ : Fin 4) :
    minkowskiGamma μ*minkowskiGamma μ=lorentzMetricDiagonal μ • (1 : DiracMatrix) := by
  rw [minkowskiGamma_as_scale, smul_mul_smul, euclideanGamma_square]
  by_cases h : μ=0 <;> simp [h,lorentzMetricDiagonal]

theorem minkowskiGamma_anticomm {μ ν : Fin 4} (h : μ ≠ ν) :
    minkowskiGamma μ*minkowskiGamma ν + minkowskiGamma ν*minkowskiGamma μ=0 := by
  have he := euclideanGamma_clifford μ ν
  rw [if_neg h] at he
  rw [minkowskiGamma_as_scale μ,minkowskiGamma_as_scale ν,smul_mul_smul,smul_mul_smul,
    mul_comm (if ν=0 then (1 : ℂ) else Complex.I) (if μ=0 then (1 : ℂ) else Complex.I),
    ← smul_add,he,smul_zero]

theorem minkowskiGamma_trace_mul (μ ν : Fin 4) :
    Matrix.trace (minkowskiGamma μ*minkowskiGamma ν) =
      if μ=ν then 4*lorentzMetricDiagonal μ else 0 := by
  by_cases h : μ=ν
  · subst ν
    simp [minkowskiGamma_square,Matrix.trace_smul,Matrix.trace_one,mul_comm]
  · rw [if_neg h]
    have ht := congrArg Matrix.trace (minkowskiGamma_anticomm h)
    rw [Matrix.trace_add,Matrix.trace_zero,
      Matrix.trace_mul_comm (minkowskiGamma ν) (minkowskiGamma μ)] at ht
    linear_combination ht/2

theorem minkowskiGamma_conjugation (μ ν : Fin 4) :
    lorentzMetricDiagonal μ • (minkowskiGamma μ*minkowskiGamma ν*minkowskiGamma μ) =
      (if μ=ν then (2 : ℂ) • minkowskiGamma ν else 0)-minkowskiGamma ν := by
  by_cases h : μ=ν
  · subst ν
    rw [if_pos rfl,minkowskiGamma_square,Matrix.smul_mul,Matrix.one_mul,
      smul_smul,lorentzMetricDiagonal_square,one_smul]
    module
  · have ha := eq_neg_of_add_eq_zero_left (minkowskiGamma_anticomm h)
    rw [if_neg h,zero_sub,ha,neg_mul,mul_assoc,minkowskiGamma_square,
      Matrix.mul_smul,Matrix.mul_one,smul_neg,smul_smul,lorentzMetricDiagonal_square,one_smul]

theorem minkowskiGamma_contracted (ν : Fin 4) :
    (∑ μ : Fin 4, lorentzMetricDiagonal μ •
      (minkowskiGamma μ*minkowskiGamma ν*minkowskiGamma μ)) =
      (-2 : ℂ) • minkowskiGamma ν := by
  simp_rw [minkowskiGamma_conjugation]
  simp only [Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  module

theorem minkowskiGamma_square_sum :
    (∑ μ : Fin 4, lorentzMetricDiagonal μ • (minkowskiGamma μ*minkowskiGamma μ)) =
      (4 : ℂ) • (1 : DiracMatrix) := by
  simp only [minkowskiGamma_square,smul_smul,lorentzMetricDiagonal_square,one_smul,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  module

theorem minkowskiSlash_trace (p : Fin 4 → ℝ) : Matrix.trace (minkowskiSlash p) = 0 := by
  simp [minkowskiSlash, Matrix.trace_sum, minkowskiGamma_trace]

theorem minkowskiSlash_trace_mul (p q : Fin 4 → ℝ) :
    Matrix.trace (minkowskiSlash p*minkowskiSlash q) = (4*lorentzPairing p q : ℝ) := by
  unfold minkowskiSlash
  simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, minkowskiGamma_trace_mul,
    smul_eq_mul]
  simp [lorentzMetricDiagonal, Fin.sum_univ_succ, lorentzPairing]
  ring

theorem minkowski_clifford_contracted (q : Fin 4 → ℝ) (m : ℝ) :
    (∑ μ : Fin 4, lorentzMetricDiagonal μ •
      (minkowskiGamma μ*(minkowskiSlash q-(m : ℂ) • 1)*minkowskiGamma μ)) =
      (-2 : ℂ) • minkowskiSlash q - (4*(m : ℂ)) • 1 := by
  simp only [mul_sub, sub_mul, smul_sub, Finset.sum_sub_distrib,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  have hm : (∑ μ : Fin 4, lorentzMetricDiagonal μ •
      ((m : ℂ) • (minkowskiGamma μ*minkowskiGamma μ))) =
      (4*(m : ℂ)) • (1 : DiracMatrix) := by
    simp_rw [smul_comm (lorentzMetricDiagonal _) (m : ℂ)]
    rw [← Finset.smul_sum, minkowskiGamma_square_sum, smul_smul]
    congr 1
    ring
  rw [hm]
  congr 1
  unfold minkowskiSlash
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ν _
  simp_rw [smul_comm (lorentzMetricDiagonal _) (lorentzMetricDiagonal ν*(q ν : ℂ))]
  rw [← Finset.smul_sum, minkowskiGamma_contracted, smul_comm]

theorem unitVertexCurrentTensor_lorentz_trace (m : ℝ) (p q : Fin 4 → ℝ) :
    (∑ μ : Fin 4, lorentzMetricDiagonal μ * unitVertexCurrentTensor m p q μ μ) =
      (-8*lorentzPairing p q-16*m^2 : ℝ) := by
  have he : (∑ μ : Fin 4, lorentzMetricDiagonal μ * unitVertexCurrentTensor m p q μ μ) =
      Matrix.trace ((minkowskiSlash p+(m : ℂ) • 1) *
        (∑ μ : Fin 4, lorentzMetricDiagonal μ •
          (minkowskiGamma μ*(minkowskiSlash q-(m : ℂ) • 1)*minkowskiGamma μ))) := by
    rw [Matrix.mul_sum, Matrix.trace_sum]
    apply Finset.sum_congr rfl
    intro μ _
    simp only [unitVertexCurrentTensor, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul, mul_assoc]
  rw [he, minkowski_clifford_contracted]
  simp only [mul_sub, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_one, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul,
    minkowskiSlash_trace, minkowskiSlash_trace_mul, smul_eq_mul, mul_zero, add_zero,
    Matrix.trace_one, Fintype.card_fin]
  push_cast
  ring

theorem lorentzPairing_sum (p q : Fin 4 → ℝ) :
    feynmanLorentzSquare (p+q) = feynmanLorentzSquare p + feynmanLorentzSquare q +
      2*lorentzPairing p q := by
  simp only [feynmanLorentzSquare, lorentzPairing, Pi.add_apply]
  ring

theorem unitVertexCurrentTensor_two_particle_trace (m s : ℝ) (p q : Fin 4 → ℝ)
    (hp : feynmanLorentzSquare p=m^2) (hq : feynmanLorentzSquare q=m^2)
    (hP : feynmanLorentzSquare (p+q)=s) :
    (∑ μ : Fin 4, lorentzMetricDiagonal μ * unitVertexCurrentTensor m p q μ μ) =
      (-4*(s+2*m^2) : ℝ) := by
  rw [unitVertexCurrentTensor_lorentz_trace]
  have h := lorentzPairing_sum p q
  rw [hp,hq,hP] at h
  congr 1
  linarith

end UV
