import UV.WilsonSmoothEndpoint
import UV.CompletionDiracArrowChirality
import UV.WilsonFinishMixed
import UV.WilsonFiniteSourceAverage

/-! Fourier realization of the selected four-node curvature pairing.
All copies have the same owner variables. The local multiplier is a sum
of jet squares, while the two link orientations are adjoint matrices. -/
noncomputable section
namespace UV.WilsonCharge.Chart
open Matrix Finset UV.DiracArrow UV.FurtherCurvatureShell UV.ExtendCurvaturePotential
open scoped ComplexConjugate Kronecker

abbrev Jet := Option (Fin 4)
abbrev Copy := (Jet × Jet) ⊕ (Fin 4 × Bool)

/-- Symbol of the unchanged field or one ordinary carrier derivative. -/
def derivative (p : TorusMode) : Jet → ℂ
  | none => 1
  | some j => Complex.I * (p j:ℂ)

def jetSquare (p : TorusMode) (a b : Jet) :=
  conj (derivative p a*derivative p b)*(derivative p a*derivative p b)

theorem jet_total (p : TorusMode) :
    (∑ a,∑ b,jetSquare p a b) = (((1+∑ j,(p j:ℝ)^2)^2:ℝ):ℂ) := by
  let r := fun a => conj (derivative p a)*derivative p a
  have eq (a b) : jetSquare p a b=r a*r b := by
    unfold jetSquare r
    rw [map_mul]; ring
  have total : (∑ a,r a) = ((1+∑ j,(p j:ℝ)^2:ℝ):ℂ) := by
    rw [Fintype.sum_option]
    simp only [r,derivative,map_one,one_mul,Complex.ofReal_add,Complex.ofReal_one,
      Complex.ofReal_sum,Complex.ofReal_pow,Complex.ofReal_intCast]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [map_mul,Complex.conj_I,map_intCast]
    linear_combination -((p j:ℂ)^2)*Complex.I_sq
  rw [Complex.ofReal_pow,sq,←total,Finset.sum_mul]
  simp only [eq,Finset.mul_sum]

variable {K : Type} [Fintype K] [DecidableEq K]
abbrev Mat (I : Type) := Matrix I I ℂ

def transport (mode : K→TorusMode) (U : Fin 4→Mat K) : Copy → Mat K
  | .inl (a,b) => diagonal fun k => jetSquare (mode k) a b
  | .inr (j,s) => if s then U j else (U j)ᴴ

def spin (m w g : ℝ) (h : Fin 4→ℝ) : Copy → DiracMatrix
  | .inl _ => ((m+4*w:ℝ):ℂ) • 1
  | .inr (j,s) => (g:ℂ) • wilsonVisitSpin j (if s then 1 else -1) (h j) w

def flatBlock (mode : K→TorusMode) (m w g : ℝ) (h : Fin 4→ℝ) (U : Fin 4→Mat K) :=
  ∑ z : Copy, spin m w g h z ⊗ₖ transport mode U z

omit [Fintype K] in
private theorem local_block (mode : K→TorusMode) (m w g : ℝ) (h : Fin 4→ℝ) (U : Fin 4→Mat K) :
    (∑ z : Jet × Jet, spin m w g h (.inl z) ⊗ₖ transport mode U (.inl z)) =
      principalSection mode m w := by
  ext ⟨a,i⟩ ⟨b,k⟩
  by_cases ha : a=b
  · subst b
    by_cases hi : i=k
    · subst k
      simp only [Matrix.sum_apply,Fintype.sum_prod_type,spin,transport,kroneckerMap_apply,
        Matrix.smul_apply,Matrix.one_apply_eq,diagonal_apply_eq,smul_eq_mul,mul_one,
        principalSection,←Finset.mul_sum,jet_total,wilsonPrincipal,Complex.ofReal_mul]
    · simp [Matrix.sum_apply,spin,transport,hi,principalSection]
  · simp [Matrix.sum_apply,spin,transport,ha,principalSection]

omit [Fintype K] in
private theorem segment_block (mode : K→TorusMode) (m w g : ℝ) (h : Fin 4→ℝ) (U : Fin 4→Mat K) :
    (∑ z : Fin 4 × Bool, spin m w g h (.inr z) ⊗ₖ transport mode U (.inr z)) =
      (g:ℂ) • kineticBlock w h U := by
  rw [Fintype.sum_prod_type,kineticBlock,Finset.smul_sum]
  apply sum_congr rfl
  intro j _
  rw [Fintype.sum_bool]
  ext ⟨a,i⟩ ⟨b,k⟩
  by_cases eq : a=b
  · subst b; simp [spin,transport,wilsonVisitSpin]; ring
  · simp [spin,transport,wilsonVisitSpin,eq]; ring

omit [Fintype K] in
theorem flat_eq_section (mode : K→TorusMode) (m w g : ℝ) (h : Fin 4→ℝ) (U : Fin 4→Mat K) :
    flatBlock mode m w g h U=fullSection mode m w g h U := by
  rw [flatBlock,Fintype.sum_sum_type,local_block,segment_block,fullSection]

def swapBlock (D : Mat (Fin 4 × K)) := D.submatrix (Equiv.prodComm K (Fin 4)) (Equiv.prodComm K (Fin 4))

def gamma (K : Type) [DecidableEq K] := normalCoverGamma5 ⊗ₖ (1 : Mat K)

theorem swap_gamma : swapBlock (gamma K)=ownerGamma5 K := by
  ext ⟨i,a⟩ ⟨k,b⟩
  rw [owner_gamma5_entry]
  by_cases hi : i=k <;> simp [swapBlock,gamma,hi,normalCoverGamma5,ExpandedFredholm.diracGamma5]

theorem hermitian_block (mode : K→TorusMode) (m w g : ℝ) (h : Fin 4→ℝ) (U : Fin 4→Mat K) :
    (ownerGamma5 K * swapBlock (flatBlock mode m w g h U)).IsHermitian := by
  rw [flat_eq_section,←swap_gamma,swapBlock,swapBlock,submatrix_mul_equiv]
  apply Matrix.IsHermitian.submatrix
  have star : (gamma K)ᴴ=gamma K := by
    rw [gamma,conjTranspose_kronecker,normal_chirality_hermitian,conjTranspose_one]
  have square : gamma K*gamma K=1 := by
    rw [gamma,←mul_kronecker_mul,normal_chirality_square,one_mul,one_kronecker_one]
  have chir : (fullSection mode m w g h U)ᴴ = gamma K*fullSection mode m w g h U*gamma K :=
    (section_chirality mode m w g h U).symm
  rw [Matrix.IsHermitian,conjTranspose_mul,star,chir,Matrix.mul_assoc _ (gamma K) (gamma K),square,mul_one]

end UV.WilsonCharge.Chart
