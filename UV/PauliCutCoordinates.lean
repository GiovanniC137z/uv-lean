import UV.PauliCutBasis

/-! Transport from the standard Dirac blocks to the spin coordinates
of the fixed sector-plane free inverse. -/
noncomputable section
namespace UV.PauliCut
open Matrix
open scoped Matrix

/-- The columns are the four Dirac basis states in the original spin coordinates. -/
def changeSpinBasis : Matrix (Fin 4) Four ℂ := (1/2:ℂ) •
  fromCols (!![1,1;1,-1;1,1;1,-1] : Matrix (Fin 4) (Fin 2) ℂ)
    (!![-1,-1;1,-1;1,1;-1,1] : Matrix (Fin 4) (Fin 2) ℂ)

set_option maxHeartbeats 1200000 in
theorem changeSpinBasis_unitary :
    changeSpinBasisᴴ * changeSpinBasis=1 ∧ changeSpinBasis * changeSpinBasisᴴ=1 := by
  constructor
  · ext i j
    rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
      norm_num [changeSpinBasis,conjTranspose_apply,mul_apply,Fin.sum_univ_succ,one_apply,fromCols] <;> decide
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [changeSpinBasis,conjTranspose_apply,mul_apply,Fintype.sum_sum_type,
        Fin.sum_univ_succ,one_apply,fromCols]

private theorem spatial_0 :
    minkowskiGamma 1 * changeSpinBasis=changeSpinBasis * spaceMatrix 0 := by
  let J : DiracMatrix := !![0,0,-Complex.I,0;0,0,0,-Complex.I;Complex.I,0,0,0;0,Complex.I,0,0]
  let p : Two := !![0,1;1,0]
  change (Complex.I • J)*changeSpinBasis=changeSpinBasis*fromBlocks 0 p (-p) 0
  unfold changeSpinBasis
  rw [Matrix.mul_smul,Matrix.smul_mul (1/2:ℂ)]
  congr 1
  ext j l
  rcases l with l|l <;> fin_cases j <;> fin_cases l <;>
    norm_num [J,p,fromBlocks,fromCols,mul_apply,Fintype.sum_sum_type,Fin.sum_univ_succ,Complex.I_sq]

private theorem spatial_1 :
    minkowskiGamma 2 * changeSpinBasis=changeSpinBasis * spaceMatrix 1 := by
  let J : DiracMatrix := !![0,1,0,0;1,0,0,0;0,0,0,-1;0,0,-1,0]
  let p : Two := !![0,-Complex.I;Complex.I,0]
  change (Complex.I • J)*changeSpinBasis=changeSpinBasis*fromBlocks 0 p (-p) 0
  unfold changeSpinBasis
  rw [Matrix.mul_smul,Matrix.smul_mul (1/2:ℂ)]
  congr 1
  ext j l
  rcases l with l|l <;> fin_cases j <;> fin_cases l <;>
    norm_num [J,p,fromBlocks,fromCols,mul_apply,Fintype.sum_sum_type,Fin.sum_univ_succ,Complex.I_sq]

private theorem spatial_2 :
    minkowskiGamma 3 * changeSpinBasis=changeSpinBasis * spaceMatrix 2 := by
  let J : DiracMatrix := !![0,-Complex.I,0,0;Complex.I,0,0,0;0,0,0,Complex.I;0,0,-Complex.I,0]
  let p : Two := !![1,0;0,-1]
  change (Complex.I • J)*changeSpinBasis=changeSpinBasis*fromBlocks 0 p (-p) 0
  unfold changeSpinBasis
  rw [Matrix.mul_smul,Matrix.smul_mul (1/2:ℂ)]
  congr 1
  ext j l
  rcases l with l|l <;> fin_cases j <;> fin_cases l <;>
    norm_num [J,p,fromBlocks,fromCols,mul_apply,Fintype.sum_sum_type,Fin.sum_univ_succ,Complex.I_sq]

theorem spin_coordinates :
    minkowskiGamma 0 * changeSpinBasis = changeSpinBasis * timeMatrix ∧
    ∀ i : Fin 3, minkowskiGamma i.succ * changeSpinBasis = changeSpinBasis * spaceMatrix i := by
  constructor
  · unfold changeSpinBasis
    rw [Matrix.mul_smul,Matrix.smul_mul]
    congr 1
    ext j l
    rcases l with l|l <;> fin_cases j <;> fin_cases l <;>
      norm_num [timeMatrix,minkowskiGamma,euclideanGamma,fromBlocks,fromCols,
        mul_apply,Fintype.sum_sum_type,Fin.sum_univ_succ,one_apply]
  · intro i
    fin_cases i
    · exact spatial_0
    · exact spatial_1
    · exact spatial_2

end UV.PauliCut
