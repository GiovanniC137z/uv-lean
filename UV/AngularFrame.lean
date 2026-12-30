import UV.RestContact
import Mathlib.LinearAlgebra.CrossProduct

/-! Pauli matrices in the Berry frame on the selected Euclidean plane. -/
noncomputable section
namespace UV.AngularFrame
open UV.PauliCut UV.RestContact Matrix Complex
open scoped Matrix ComplexConjugate

def half (n : Fin 3 → ℝ) (θ : ℝ) : Two :=
  (Real.cos (θ/2):ℂ) • (1:Two) + (I*Real.sin (θ/2)) • sigma n

def frame (n : Fin 3 → ℝ) (θ : ℝ) :=
  ((Real.sqrt 2:ℂ)⁻¹) • fromRows (half n θ) (half n θ)ᴴ

def spatial (j : Fin 3) : Op :=
  fromBlocks 0 (I • pauli j) ((-I) • pauli j) 0

def axis (i : Fin 3) : Fin 3 → ℝ := Pi.single i 1

theorem sig_herm (n : Fin 3 → ℝ) : (sigma n)ᴴ=sigma n := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigma]
  ring

set_option maxHeartbeats 1200000 in
theorem cross_comm (n : Fin 3 → ℝ) (j : Fin 3) :
    pauli j * sigma n - sigma n * pauli j = (-2*I) • sigma (n ⨯₃ axis j) := by
  have he : pauli j=sigma (axis j) := by
    have h0 : (2 : Fin 3) ≠ 0 := by decide
    have h1 : (2 : Fin 3) ≠ 1 := by decide
    have h2 : (2 : Fin 3) = ⟨2,by decide⟩ := rfl
    fin_cases j <;> norm_num [sigma,pauli,axis,Pi.single_apply,h0,h1]
    simp [h2]
  rw [he]
  generalize axis j = v
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [sigma,mul_apply,Fin.sum_univ_succ,cross_apply] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

theorem projected (n : Fin 3 → ℝ) (θ : ℝ) (j : Fin 3) :
    (frame n θ)ᴴ * (helicityMatrix * spatial j) * frame n θ =
      (-I*Real.sin θ) • sigma (n ⨯₃ axis j) := by
  have ht : ((Real.sqrt 2:ℂ)⁻¹)*((Real.sqrt 2:ℂ)⁻¹)=1/2 := by
    rw [←mul_inv,←Complex.ofReal_mul,Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hh : (half n θ)ᴴ = (Real.cos (θ/2):ℂ) • (1:Two) + (-I*Real.sin (θ/2)) • sigma n := by
    simp only [half,conjTranspose_add,conjTranspose_smul,sig_herm,conjTranspose_one,Complex.star_def,
      Complex.conj_ofReal,map_mul,Complex.conj_I]
  have H : Real.sin θ=2*Real.sin (θ/2)*Real.cos (θ/2) := by
    rw [←Real.sin_two_mul, mul_div_cancel₀ _ (by norm_num)]
  rw [frame,helicityMatrix,spatial,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,smul_smul]
  simp only [star_inv₀, Complex.star_def,Complex.conj_ofReal,ht,
    conjTranspose_fromRows_eq_fromCols_conjTranspose,conjTranspose_conjTranspose,fromBlocks_multiply,
    fromCols_mul_fromBlocks,fromCols_mul_fromRows,Matrix.zero_mul,Matrix.mul_zero,Matrix.one_mul,
    add_zero,zero_add]
  rw [hh]
  rw [H]
  rw [Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_ofNat]
  simp only [half, Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Matrix.one_mul,Matrix.mul_one,smul_add]
  let t : ℂ := (Real.cos (θ/2):ℂ)*Real.sin (θ/2)
  calc
    _ = (t*(-I^2)) • (pauli j * sigma n - sigma n * pauli j) := by
      unfold t
      module
    _ = _ := by
      rw [cross_comm,Complex.I_sq,smul_smul]
      unfold t
      congr 1
      ring

end UV.AngularFrame
