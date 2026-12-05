import UV.PauliCutSpin

/-! Unitary removal of a pseudoscalar mass and the induced rotation of
the Pauli matrix. Reversing the rotation changes the singlet phase. -/
noncomputable section
namespace UV.PauliCut
open Matrix Real
open scoped Matrix ComplexConjugate

def chiral (a b : ℝ) : Op := (a:ℂ) • 1 + (Complex.I*b) • helicityMatrix

private theorem helicity_sq : helicityMatrix*helicityMatrix=1 := by
  simp [helicityMatrix,fromBlocks_multiply,Matrix.fromBlocks_one]

private theorem helicity_star : helicityMatrixᴴ=helicityMatrix := by
  simp [helicityMatrix,fromBlocks_conjTranspose]

private theorem chiral_star (a b : ℝ) : (chiral a b)ᴴ=(a:ℂ) • 1-(Complex.I*b) • helicityMatrix := by
  simp [chiral,conjTranspose_add,helicity_star,sub_eq_add_neg]

theorem chiral_unitary {a b : ℝ} (unit : a^2+b^2=1) :
    (chiral a b)ᴴ * chiral a b=1 ∧ chiral a b * (chiral a b)ᴴ=1 := by
  have u : (a:ℂ)^2+(b:ℂ)^2=1 := by exact_mod_cast unit
  have ii := Complex.I_sq
  rw [chiral_star,chiral]
  constructor <;> simp only [add_mul,sub_mul,mul_add,mul_sub,smul_mul_smul,Matrix.one_mul,
    Matrix.mul_one,helicity_sq] <;> match_scalars <;> ring_nf <;> simp [Complex.I_sq,u]

private theorem rotated (a b : ℝ) (J : Op) (s : ℂ) (swap : helicityMatrix*J=s • (J*helicityMatrix)) :
    (chiral a b)ᴴ * J * chiral a b =
      ((a:ℂ)^2+s*(b:ℂ)^2) • J +
      (Complex.I*(1-s)*a*b) • (J*helicityMatrix) := by
  have twice : J*helicityMatrix*helicityMatrix=J := by rw [mul_assoc,helicity_sq,Matrix.mul_one]
  rw [chiral_star,chiral]
  simp only [sub_mul,mul_add,mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,
    swap,twice,smul_smul]
  match_scalars <;> ring_nf
  simp [Complex.I_sq]

private theorem alpha_even (i : Fin 3) :
    helicityMatrix*alphaMatrix i=alphaMatrix i*helicityMatrix := by
  simp [helicityMatrix,alphaMatrix,fromBlocks_multiply]

private theorem gamma_odd (i : Fin 3) :
    helicityMatrix*spaceMatrix i= -(spaceMatrix i*helicityMatrix) := by
  simp [helicityMatrix,spaceMatrix,fromBlocks_multiply,fromBlocks_neg]

private theorem time_odd : helicityMatrix*timeMatrix= -(timeMatrix*helicityMatrix) := by
  simp [helicityMatrix,timeMatrix,fromBlocks_multiply,fromBlocks_neg]

/-- The real mass and twist fix the rotation. It leaves the Dirac current
in place and supplies the magnetic and electric dipole terms. -/
theorem mass_rotation {m M h : ℝ} (hm : 0<m) (hM : 0<M) (hh : 0≤h) (shell : M^2=m^2+h^2)
    (i : Fin 3) :
    let U := chiral (large (m/M)) (small (m/M))
    Uᴴ*U=1 ∧
    Uᴴ*((M:ℂ) • timeMatrix)*U = (m:ℂ) • timeMatrix + (Complex.I*h) • (timeMatrix*helicityMatrix) ∧
    Uᴴ*alphaMatrix i*U = alphaMatrix i ∧
    Uᴴ*spaceMatrix i*U = ((m:ℂ)/M) • spaceMatrix i +
      (Complex.I*(h/M:ℝ)) • (spaceMatrix i*helicityMatrix) := by
  intro U
  have le : m≤M := (sq_le_sq₀ hm.le hM.le).mp (by linarith [sq_nonneg h])
  obtain ⟨h₁,h₂,h₃⟩ := mixing_identities (div_nonneg hm.le hM.le) ((div_le_one hM).mpr le)
  have hv : speed (m/M)=h/M := by
    have rad : 1-(m/M)^2=(h/M)^2 := by field_simp; linarith
    rw [speed,rad,Real.sqrt_sq (div_nonneg hh hM.le)]
  rw [hv] at h₃
  let a := large (m/M)
  let b := small (m/M)
  have one : (a:ℂ)^2+(b:ℂ)^2=1 := by exact_mod_cast h₁
  have diff : (a:ℂ)^2-(b:ℂ)^2=m/M := by exact_mod_cast h₂
  have mix : 2*(a:ℂ)*b=h/M := by exact_mod_cast h₃
  have odd (J : Op) (hj : helicityMatrix*J= -(J*helicityMatrix)) :
      Uᴴ*J*U=((m:ℂ)/M) • J + (Complex.I*((h:ℂ)/M)) • (J*helicityMatrix) := by
    have g := rotated a b J (-1) (by simpa using hj)
    change (chiral a b)ᴴ*J*chiral a b=_
    rw [g,←diff,←mix]
    module
  refine ⟨(chiral_unitary h₁).1,?_,?_,?_⟩
  · rw [Matrix.mul_smul,Matrix.smul_mul,odd _ time_odd,smul_add,smul_smul,smul_smul]
    have nz : (M:ℂ)≠0 := by exact_mod_cast hM.ne'
    field_simp
  · have g := rotated a b (alphaMatrix i) 1 (by simpa using alpha_even i)
    simpa [U,a,b,one] using g
  · simpa [Complex.ofReal_div,Complex.coe_smul] using odd _ (gamma_odd i)

end UV.PauliCut
