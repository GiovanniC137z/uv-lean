import UV.CompleteCarrierLines
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Exact reconstruction of supplied completed source coefficients. The
two representatives remain independent until a stated reflection relation
is imposed. Physical source channels and their scattering limits are the
separate admissions made in the manuscript. -/
noncomputable section
open scoped ComplexConjugate BigOperators

namespace UV

def completedScalarLine (Rplus Rminus : ℂ → ℂ) (s η ε r : ℝ) : Carrier.Algebra :=
  (Complex.I*(η*r : ℝ)*Rplus ((s : ℂ)+Complex.I*(η*ε : ℝ)),
    -Complex.I*(η*r : ℝ)*Rminus ((s : ℂ)-Complex.I*(η*ε : ℝ)))

theorem completed_scalar_line_projectors (Rplus Rminus : ℂ → ℂ) (s η ε r : ℝ) :
    Carrier.quotientCharacterEquiv.symm (completedScalarLine Rplus Rminus s η ε r) =
      (Complex.I*(η*r : ℝ)*Rplus ((s : ℂ)+Complex.I*(η*ε : ℝ))) • Carrier.projectorPlus +
      (-Complex.I*(η*r : ℝ)*Rminus ((s : ℂ)-Complex.I*(η*ε : ℝ))) • Carrier.projectorMinus := by
  simpa only [AlgEquiv.apply_symm_apply, completedScalarLine] using
    Carrier.quotient_character_reconstruction
      (Carrier.quotientCharacterEquiv.symm (completedScalarLine Rplus Rminus s η ε r))

theorem completed_scalar_line_reflected (Rplus Rminus : ℂ → ℂ)
    (hreflect : ∀ z, Rminus (conj z)=conj (Rplus z)) (s η ε r : ℝ) :
    completedScalarLine Rplus Rminus s η ε r =
      completeDirectedLine η r (Rplus ((s : ℂ)+Complex.I*(η*ε : ℝ))) := by
  rw [completeDirectedLine_as_embedding]
  apply Prod.ext
  · rfl
  · have hr := hreflect ((s : ℂ)+Complex.I*(η*ε : ℝ))
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
      neg_mul, ← sub_eq_add_neg] at hr
    simp only [Complex.ofReal_mul] at hr
    simp [completedScalarLine, Carrier.directedEmbedding, hr]

def completedSourceMatrix {A P : Type*} (Cplus Cminus : A → A → P → ℂ)
    (a b : A) (p : P) : Carrier.Algebra := (Cplus a b p,Cminus a b p)

theorem completed_source_matrix_projectors {A P : Type*}
    (Cplus Cminus : A → A → P → ℂ) (a b : A) (p : P) :
    Carrier.quotientCharacterEquiv.symm (completedSourceMatrix Cplus Cminus a b p) =
      Cplus a b p • Carrier.projectorPlus+Cminus a b p • Carrier.projectorMinus := by
  simpa only [AlgEquiv.apply_symm_apply, completedSourceMatrix] using
    Carrier.quotient_character_reconstruction
      (Carrier.quotientCharacterEquiv.symm (completedSourceMatrix Cplus Cminus a b p))

theorem completed_source_matrix_graded_exchange {A P : Type*} [Neg P]
    (Cplus Cminus : A → A → P → ℂ) (parity : A → ℕ)
    (hp : ∀ a b p, Cplus a b p=(-1 : ℂ)^(parity a*parity b)*Cplus b a (-p))
    (hm : ∀ a b p, Cminus a b p=(-1 : ℂ)^(parity a*parity b)*Cminus b a (-p))
    (a b : A) (p : P) :
    completedSourceMatrix Cplus Cminus a b p =
      Carrier.carrierScalar ((-1 : ℂ)^(parity a*parity b))*
        completedSourceMatrix Cplus Cminus b a (-p) :=
  Prod.ext (hp a b p) (hm a b p)

theorem scalar_benchmark_reflected_reconstruction (Mplus Mminus : ℂ)
    (hreflect : Mminus=conj Mplus) :
    (Mplus,Mminus)=Carrier.directedEmbedding Mplus ∧
      (Complex.I*Mplus,-Complex.I*Mminus)=
        Carrier.directedEmbedding Complex.I*Carrier.directedEmbedding Mplus := by
  subst Mminus
  constructor
  · rfl
  · apply Prod.ext <;> simp [Carrier.directedEmbedding]

theorem scalar_benchmark_Dyson_parities (A B : ℝ) :
    Carrier.directedEmbedding (A+Complex.I*B) =
        Carrier.carrierScalar A+Carrier.directedEmbedding Complex.I*Carrier.carrierScalar B ∧
      Carrier.directedEmbedding Complex.I*Carrier.directedEmbedding (A+Complex.I*B) =
        -Carrier.carrierScalar B+Carrier.directedEmbedding Complex.I*Carrier.carrierScalar A := by
  constructor <;> apply Prod.ext <;>
    simp [Carrier.directedEmbedding, Carrier.carrierScalar, mul_add,
      ← mul_assoc, add_comm]

theorem scalar_benchmark_tree_Dyson (lam : ℝ) :
    Carrier.directedEmbedding (-lam : ℝ) = -Carrier.carrierScalar lam ∧
      Carrier.directedEmbedding Complex.I*Carrier.directedEmbedding (-lam : ℝ) =
        -Carrier.carrierScalar lam*Carrier.directedEmbedding Complex.I := by
  constructor <;> apply Prod.ext <;>
    simp [Carrier.directedEmbedding, Carrier.carrierScalar, mul_comm]

def characterMatrix {n : Type*} (A B : Matrix n n ℂ) : Matrix n n Carrier.Algebra :=
  fun i j => (A i j,B i j)

theorem characterMatrix_mul {n : Type*} [Fintype n] (A B C D : Matrix n n ℂ) :
    characterMatrix A B*characterMatrix C D = characterMatrix (A*C) (B*D) := by
  ext i j <;> simp [characterMatrix, Matrix.mul_apply, ← prod_mk_sum]

theorem characterMatrix_trace {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    Matrix.trace (characterMatrix A B)=(Matrix.trace A,Matrix.trace B) := by
  simp [Matrix.trace, Matrix.diag, characterMatrix, ← prod_mk_sum]

theorem characterMatrix_inverse {n : Type*} [Fintype n] [DecidableEq n]
    (A B Ainv Binv : Matrix n n ℂ)
    (ha : Ainv*A=1 ∧ A*Ainv=1) (hb : Binv*B=1 ∧ B*Binv=1) :
    characterMatrix Ainv Binv*characterMatrix A B=1 ∧
      characterMatrix A B*characterMatrix Ainv Binv=1 := by
  have hone : characterMatrix (1 : Matrix n n ℂ) 1=1 := by
    ext i j <;> by_cases h : i=j <;> simp [characterMatrix, Matrix.one_apply,h]
  constructor <;> rw [characterMatrix_mul]
  · rw [ha.1,hb.1,hone]
  · rw [ha.2,hb.2,hone]

theorem characterMatrix_Ward {n ι : Type*} [Fintype ι]
    (q : ι → ℂ) (Gp Gm : ι → Matrix n n ℂ) (Ap Bp Am Bm : Matrix n n ℂ)
    (hp : ∑ μ, q μ • Gp μ=Ap-Bp) (hm : ∑ μ, q μ • Gm μ=Am-Bm) :
    (∑ μ, q μ • characterMatrix (Gp μ) (Gm μ)) =
      characterMatrix Ap Am-characterMatrix Bp Bm := by
  ext i j
  · simpa [characterMatrix, Matrix.sum_apply, Matrix.smul_apply, ← prod_mk_sum] using
      congrArg (fun A : Matrix n n ℂ => A i j) hp
  · simpa [characterMatrix, Matrix.sum_apply, Matrix.smul_apply, ← prod_mk_sum] using
      congrArg (fun A : Matrix n n ℂ => A i j) hm

end UV
