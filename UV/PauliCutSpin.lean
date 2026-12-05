import UV.PauliCutBasis

/-! Normalized particle and antiparticle states of the massive free Dirac
operator in the pair rest frame. Each reduced row is a two-by-two matrix
of genuine spin amplitudes. The fourth spin structure is a singlet. -/
noncomputable section
namespace UV.PauliCut
open Matrix Real
open scoped Matrix ComplexConjugate

def large (x : ℝ) := sqrt ((1+x)/2)
def small (x : ℝ) := sqrt ((1-x)/2)
def speed (x : ℝ) := sqrt (1-x^2)

theorem mixing_identities {x : ℝ} (hx : 0≤x) (hx' : x≤1) :
    large x^2+small x^2=1 ∧ large x^2-small x^2=x ∧ 2*large x*small x=speed x := by
  have a : large x^2=(1+x)/2 := Real.sq_sqrt (by positivity)
  have b : small x^2=(1-x)/2 := Real.sq_sqrt (by linarith)
  refine ⟨by rw [a,b]; ring,by rw [a,b]; ring,?_⟩
  apply (sq_eq_sq₀ (by unfold large small; positivity) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by nlinarith only [mul_nonneg (sub_nonneg.mpr hx') (show 0≤1+x by positivity)]),mul_pow,mul_pow,a,b]
  ring

def positiveFrame (a b : ℝ) : SpinFrame := fromRows ((a:ℂ) • (1:Two)) ((b:ℂ) • pauli 2)
def negativeFrame (a b : ℝ) : SpinFrame := fromRows ((-(b:ℂ)) • pauli 2) ((a:ℂ) • (1:Two))

def row (a b : ℝ) (J : Op) : Two := (positiveFrame a b)ᴴ * (J * negativeFrame a b)

theorem frame_orthonormal {a b : ℝ} (hu : a^2+b^2=1) :
    (positiveFrame a b)ᴴ * positiveFrame a b = 1 ∧
    (negativeFrame a b)ᴴ * negativeFrame a b = 1 ∧
    (positiveFrame a b)ᴴ * negativeFrame a b = 0 := by
  have h : a*a+b*b=1 := by simpa [sq] using hu
  have h' : b*b+a*a=1 := (add_comm _ _).trans h
  simp [positiveFrame,negativeFrame,conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromCols_mul_fromRows,pauli_hermitian,smul_smul,pauli_sq,
    ←add_smul,h,h',mul_comm b a]

private theorem frame_dirac {a b x β : ℝ} (hu : a^2+b^2=1) (hx : a^2-b^2=x) (hβ : 2*a*b=β) :
    (x:ℂ) • timeMatrix * positiveFrame a b + (β:ℂ) • alphaMatrix 2 * positiveFrame a b =
      positiveFrame a b ∧
    (x:ℂ) • timeMatrix * negativeFrame a b + (β:ℂ) • alphaMatrix 2 * negativeFrame a b =
      -negativeFrame a b := by
  have a₁ : x*a+β*b=a := by rw [←hx,←hβ]; linear_combination a*hu
  have a₂ : β*a-x*b=b := by rw [←hx,←hβ]; linear_combination b*hu
  have c₁ : (x:ℂ)*a+β*b=a := by exact_mod_cast a₁
  have c₂ : (β:ℂ)*a-x*b=b := by exact_mod_cast a₂
  constructor <;> ext i j <;> rcases i with i|i <;> fin_cases i <;> fin_cases j <;>
    simp [positiveFrame,negativeFrame,timeMatrix,alphaMatrix,pauli,fromRows,fromBlocks,
      mul_apply,Fintype.sum_sum_type,Fin.sum_univ_succ,one_apply] <;> grind

/-- The on-shell frames have unit spin normalization and satisfy the
positive- and negative-energy equations of the same free Hamiltonian. -/
theorem on_shell_frames {x : ℝ} (hx : 0≤x) (hx' : x≤1) :
    let U := positiveFrame (large x) (small x)
    let V := negativeFrame (large x) (small x)
    let D := (x:ℂ) • timeMatrix + (speed x:ℂ) • alphaMatrix 2
    Uᴴ*U=1 ∧ Vᴴ*V=1 ∧ Uᴴ*V=0 ∧ D*U=U ∧ D*V= -V := by
  obtain ⟨one,sub,mix⟩ := mixing_identities hx hx'
  obtain ⟨u,v,uv⟩ := frame_orthonormal one
  obtain ⟨du,dv⟩ := frame_dirac one sub mix
  exact ⟨u,v,uv,by simpa only [Matrix.add_mul] using du,by simpa only [Matrix.add_mul] using dv⟩

private theorem vector_row_raw (a b : ℝ) (i : Fin 3) :
    row a b (alphaMatrix i) = (a^2) • pauli i -
      (b^2) • (pauli 2*(pauli i*pauli 2)) := by
  simp [row,positiveFrame,negativeFrame,alphaMatrix,conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromBlocks_mul_fromRows,fromCols_mul_fromRows,pauli_hermitian,
    smul_smul,sub_eq_add_neg,pow_two]

private theorem magnetic_row_raw (a b : ℝ) (i : Fin 3) :
    row a b (spaceMatrix i) = (a^2) • pauli i +
      (b^2) • (pauli 2*(pauli i*pauli 2)) := by
  simp [row,positiveFrame,negativeFrame,spaceMatrix,conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromBlocks_mul_fromRows,fromCols_mul_fromRows,pauli_hermitian,
    smul_smul,pow_two]

private theorem dipole_row_raw (a b : ℝ) (i : Fin 3) :
    row a b (spaceMatrix i * helicityMatrix) =
      (-a*b) • (pauli i*pauli 2+pauli 2*pauli i) := by
  simp [row,positiveFrame,negativeFrame,spaceMatrix,helicityMatrix,fromBlocks_multiply,
    conjTranspose_fromRows_eq_fromCols_conjTranspose,fromBlocks_mul_fromRows,fromCols_mul_fromRows,
    pauli_hermitian,smul_smul,smul_add,mul_comm]

/-- One axial spin block and the two transverse blocks of each of the
three Clifford insertions, before the optical spin sum. -/
theorem polarized_rows {x : ℝ} (hx : 0≤x) (hx' : x≤1) (i : Fin 3) :
    let B := row (large x) (small x)
    B (alphaMatrix i) = (if i=2 then (x:ℂ) else 1) • pauli i ∧
    B (spaceMatrix i) = (if i=2 then 1 else (x:ℂ)) • pauli i ∧
    B (spaceMatrix i * helicityMatrix) = (if i=2 then -(speed x:ℂ) else 0) • (1:Two) := by
  obtain ⟨a,b,c⟩ := mixing_identities hx hx'
  dsimp only
  rw [vector_row_raw,magnetic_row_raw,dipole_row_raw]
  by_cases h : i=2
  · subst i
    simp only [ite_true,pauli_sq,Matrix.mul_one,←sub_smul,←add_smul,a,b,Complex.coe_smul]
    refine ⟨trivial,by simp,?_⟩
    rw [←c]
    simp only [←Complex.ofReal_neg,Complex.coe_smul]
    module
  · have swap : pauli 2*(pauli i*pauli 2)= -pauli i := by
      rw [←mul_assoc,pauli_anti i h,neg_mul,mul_assoc,pauli_sq,Matrix.mul_one]
    simp [h,swap,smul_neg,←sub_smul,←add_smul,a,b,pauli_anti i h,←sub_eq_add_neg]

/-- Half the sum over the two spin indices. The orthogonal Pauli and
identity matrices give separate triplet and singlet contributions. -/
def intensity (A : Two) : ℝ := (∑ i, ∑ j, Complex.normSq (A i j))/2

theorem orthogonal_intensities (i : Fin 3) (g d : ℂ) :
    intensity (g • pauli i + d • (1:Two))=Complex.normSq g+Complex.normSq d := by
  fin_cases i <;> simp [intensity,pauli,Fin.sum_univ_succ,one_apply,Complex.normSq_apply] <;> ring

end UV.PauliCut
