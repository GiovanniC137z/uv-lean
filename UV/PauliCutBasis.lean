import UV.RestShellPhysicalCurrent
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! A spin basis on the Minkowski readout of the selected plane. Its
unitary change of coordinates relates the block Dirac matrices used for
pair spin sums to the repository's four-component Clifford matrices. -/
noncomputable section
namespace UV.PauliCut
open Matrix
open scoped Matrix ComplexConjugate
abbrev Two := Matrix (Fin 2) (Fin 2) ℂ
abbrev Four := Fin 2 ⊕ Fin 2
abbrev Op := Matrix Four Four ℂ
abbrev SpinFrame := Matrix Four (Fin 2) ℂ

def pauli (i : Fin 3) : Two :=
  if i=0 then !![0,1;1,0] else if i=1 then !![0,-Complex.I;Complex.I,0]
  else !![1,0;0,-1]

def timeMatrix : Op := fromBlocks 1 0 0 (-1 : Two)
def spaceMatrix (i : Fin 3) : Op := fromBlocks 0 (pauli i) (-pauli i) 0
def alphaMatrix (i : Fin 3) : Op := fromBlocks 0 (pauli i) (pauli i) 0
def helicityMatrix : Op := fromBlocks 0 1 1 (0 : Two)

theorem canonical_alpha (i : Fin 3) : timeMatrix * spaceMatrix i = alphaMatrix i := by
  simp [timeMatrix,spaceMatrix,alphaMatrix,fromBlocks_multiply]

/-- The chiral tensor uses the same time and spatial matrices as the free inverse. -/
theorem gamma_five : Complex.I • (timeMatrix * spaceMatrix 0 * spaceMatrix 1 * spaceMatrix 2) =
    helicityMatrix := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
    norm_num [timeMatrix,spaceMatrix,helicityMatrix,pauli,fromBlocks,mul_apply,Fintype.sum_sum_type,
      Fin.sum_univ_succ,one_apply,Complex.I_sq] <;> ring_nf <;> simp [Complex.I_sq]

theorem pauli_hermitian (i : Fin 3) : (pauli i)ᴴ=pauli i := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [pauli,conjTranspose_apply]

theorem pauli_sq (i : Fin 3) : pauli i*pauli i=1 := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [pauli,mul_apply,Fin.sum_univ_succ,one_apply,Complex.I_sq]

theorem pauli_anti (i : Fin 3) (hi : i≠2) : pauli 2*pauli i= -(pauli i*pauli 2) := by
  fin_cases i <;> first | exact False.elim (hi rfl) | (ext a b; fin_cases a <;> fin_cases b <;>
    norm_num [pauli,mul_apply,Fin.sum_univ_succ,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide])

end UV.PauliCut
