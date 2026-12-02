import UV.AdditionalBRSTAlgebra

/-! Generator-level BRST computations.  Nilpotence is a conclusion here:
the input is an odd derivation and the displayed transformation laws, not a
`ClosedBRST` structure.  The non-Abelian computation is made in an arbitrary
graded associative representation, where the colour bracket is the graded
commutator.  The Abelian calculation retains the right-ordered ghost of the
Dirac conjugate field. -/

noncomputable section

namespace UV

variable {A : Type*} [Ring A] [Algebra ℚ A]
  {σ : GradingInvolution A}

/-- The graded commutator of two odd colour-valued coefficients.  The
matrix-valued ghost need not square to zero. -/
def oddColourBracket (x y : A) : A := x * y + y * x

/-- The colour commutator of an even connection with the odd ghost. -/
def connectionColourBracket (a c : A) : A := a * c - c * a

theorem oddColourBracket_self (c : A) :
    oddColourBracket c c = (2 : ℚ) • (c * c) := by
  simp [oddColourBracket, two_smul]

omit [Algebra ℚ A] in
/-- The odd Jacobi specialization follows from associativity, before
introducing any BRST operation. -/
theorem ghost_colour_jacobi (c : A) :
    c * oddColourBracket c c - oddColourBracket c c * c = 0 := by
  simp only [oddColourBracket]
  noncomm_ring

theorem connection_derivative_odd_bracket
    (d : GradedDerivative σ false) (c : A) :
    d.d (oddColourBracket c c) =
      (2 : ℚ) • oddColourBracket (d.d c) c := by
  simp only [oddColourBracket, map_add, d.leibniz, Bool.false_eq_true, ite_false]
  simp only [two_smul]

/-- The ghost transformation is the literal `-g/2 [c,c]`. -/
theorem nonabelian_ghost_rule_eq (g : ℚ) (c : A) :
    (-(g / 2)) • oddColourBracket c c = -g • (c * c) := by
  rw [oddColourBracket_self, smul_smul]
  congr 1
  ring

theorem nonabelian_ghost_nilpotent
    (s : GradedDerivative σ true) (g : ℚ) (c : A)
    (hc : σ.parity c = -c)
    (hsc : s.d c = (-(g / 2)) • oddColourBracket c c) :
    s.d (s.d c) = 0 := by
  have hsc' : s.d c = -g • (c * c) := by
    rw [hsc, nonabelian_ghost_rule_eq]
  rw [hsc', map_smul, s.leibniz, if_pos rfl, hc, hsc']
  rw [smul_mul_assoc, neg_mul, mul_smul_comm, mul_assoc, add_neg_cancel, smul_zero]

/-- The exact non-Abelian connection computation, including commutation
of BRST with the spacetime derivative. -/
theorem nonabelian_connection_nilpotent
    (s : GradedDerivative σ true) (d : GradedDerivative σ false)
    (g : ℚ) (a c : A)
    (ha : σ.parity a = a) (hc : σ.parity c = -c)
    (hsc : s.d c = (-(g / 2)) • oddColourBracket c c)
    (hsa : s.d a = d.d c + g • connectionColourBracket a c)
    (hsd : s.d (d.d c) = d.d (s.d c)) :
    s.d (s.d a) = 0 := by
  have hsc' : s.d c = -g • (c * c) := by
    rw [hsc, nonabelian_ghost_rule_eq]
  rw [hsa, map_add, map_smul, hsd, hsc', map_smul, d.leibniz]
  simp only [connectionColourBracket, map_sub, s.leibniz, ite_true,
    Bool.false_eq_true, ite_false, ha, hc, hsa, hsc', connectionColourBracket]
  simp only [Algebra.smul_def]
  have hg (x : A) : algebraMap ℚ A g * x = x * algebraMap ℚ A g :=
    Algebra.commutes g x
  simp only [map_neg]
  have hmove (x y : A) : x * (algebraMap ℚ A g * y) =
      algebraMap ℚ A g * (x * y) := by
    rw [← mul_assoc, ← hg x, mul_assoc]
  noncomm_ring
  simp only [hmove]
  abel

/-- Matter in a left representation of the same colour algebra. -/
theorem nonabelian_matter_nilpotent
    (s : GradedDerivative σ true) (g : ℚ) (c ψ : A)
    (hc : σ.parity c = -c)
    (hsc : s.d c = (-(g / 2)) • oddColourBracket c c)
    (hsψ : s.d ψ = -g • (c * ψ)) :
    s.d (s.d ψ) = 0 := by
  have hsc' : s.d c = -g • (c * c) := by
    rw [hsc, nonabelian_ghost_rule_eq]
  rw [hsψ, map_smul, s.leibniz, if_pos rfl, hc, hsc', hsψ]
  rw [smul_mul_assoc, neg_mul, mul_smul_comm, mul_assoc, add_neg_cancel, smul_zero]

theorem brst_doublet_nilpotent
    (s : GradedDerivative σ true) (antighost B : A)
    (hbar : s.d antighost = B) (hB : s.d B = 0) :
    s.d (s.d antighost) = 0 ∧ s.d (s.d B) = 0 := by
  constructor
  · rw [hbar, hB]
  · rw [hB, map_zero]

/-- The Abelian ghost square vanishes by its odd parity and the actual
supercommutation law; it is not an extra nilpotence assumption. -/
theorem abelian_ghost_square_zero
    (hA : SupercommutativeGrading σ) {c : A} (hc : σ.parity c = -c) :
    c * c = 0 := by
  have h := hA.commute true c (by simpa [koszulSign] using hc) c
  simp only [ite_true, hc, neg_mul] at h
  have ht : (2 : ℚ) • (c * c) = 0 := by
    rw [two_smul]
    calc
      c * c + c * c = -(c * c) + c * c := congrArg (fun x => x + c * c) h
      _ = 0 := neg_add_cancel _
  exact (smul_eq_zero.mp ht).resolve_left (by norm_num)

theorem abelian_left_matter_nilpotent
    (s : GradedDerivative σ true) (q c ψ : A)
    (hq : s.d q = 0) (hqEven : σ.parity q = q)
    (hc : σ.parity c = -c) (hsc : s.d c = 0)
    (hcq : c * q = q * c) (hcc : c * c = 0)
    (hsψ : s.d ψ = q * c * ψ) :
    s.d (s.d ψ) = 0 := by
  rw [hsψ, s.leibniz, s.leibniz, hq, hsc]
  simp only [zero_mul, mul_zero, add_zero, zero_add, map_mul, hqEven, hc,
    hsψ, mul_neg, ite_true, neg_mul]
  have hprod : q * c * (q * c * ψ) = 0 := by
    calc
      q * c * (q * c * ψ) = q * (c * q) * c * ψ := by noncomm_ring
      _ = q * (q * c) * c * ψ := by rw [hcq]
      _ = q * q * (c * c) * ψ := by noncomm_ring
      _ = 0 := by rw [hcc, mul_zero, zero_mul]
  rw [hprod, neg_zero]

theorem abelian_right_matter_nilpotent
    (s : GradedDerivative σ true) (q c ψbar : A)
    (hq : s.d q = 0) (hqEven : σ.parity q = q)
    (hsc : s.d c = 0)
    (hcc : c * c = 0) (hsψbar : s.d ψbar = q * ψbar * c) :
    s.d (s.d ψbar) = 0 := by
  rw [hsψbar, s.leibniz, s.leibniz, hq, hsc]
  simp only [zero_mul, mul_zero, add_zero, zero_add, ite_true, hqEven,
    hsψbar, mul_assoc, hcc]

/-- The right-ordered conjugate ghost gives the claimed invariant mass
bilinear.  Moving it to the left without the Koszul sign would fail. -/
theorem abelian_mass_bilinear_invariant
    (s : GradedDerivative σ true) (q c ψbar ψ : A)
    (hψbar : σ.parity ψbar = -ψbar)
    (hq : ψbar * q = q * ψbar)
    (hsψ : s.d ψ = q * c * ψ)
    (hsψbar : s.d ψbar = q * ψbar * c) :
    s.d (ψbar * ψ) = 0 := by
  rw [s.leibniz, if_pos rfl, hψbar, hsψ, hsψbar]
  simp only [neg_mul, ← mul_assoc, hq]
  abel

/-- Abelian covariant derivative transformation, with the source's
`s A = -∂c` and `Dψ = ∂ψ + q A ψ` conventions. -/
theorem abelian_covariant_derivative_transforms
    (s : GradedDerivative σ true) (d : GradedDerivative σ false)
    (q a c ψ : A)
    (hq : s.d q = 0) (hdq : d.d q = 0)
    (hqEven : σ.parity q = q) (ha : σ.parity a = a)
    (hqa : a * q = q * a) (hqc : c * q = q * c)
    (hac : a * c = c * a)
    (hsa : s.d a = -d.d c) (hsψ : s.d ψ = q * c * ψ)
    (hsd : s.d (d.d ψ) = d.d (s.d ψ)) :
    s.d (d.d ψ + q * a * ψ) = q * c * (d.d ψ + q * a * ψ) := by
  rw [map_add, hsd, hsψ, d.leibniz, d.leibniz, s.leibniz, s.leibniz]
  simp only [Bool.false_eq_true, ite_false, ite_true, hq, hdq,
    hsa, hsψ, zero_mul, zero_add, map_mul, hqEven, ha]
  have haQ (x : A) : a * (q * x) = q * (a * x) := by
    rw [← mul_assoc, hqa, mul_assoc]
  have hcQ (x : A) : c * (q * x) = q * (c * x) := by
    rw [← mul_assoc, hqc, mul_assoc]
  have haC (x : A) : a * (c * x) = c * (a * x) := by
    rw [← mul_assoc, hac, mul_assoc]
  noncomm_ring
  simp only [haQ, hcQ, haC]

theorem abelian_connection_nilpotent
    (s : GradedDerivative σ true) (d : GradedDerivative σ false)
    (a c : A) (hsa : s.d a = -d.d c) (hsc : s.d c = 0)
    (hsd : s.d (d.d c) = d.d (s.d c)) :
    s.d (s.d a) = 0 := by
  rw [hsa, map_neg, hsd, hsc, map_zero, neg_zero]

theorem abelian_curvature_invariant
    (s : GradedDerivative σ true) (dμ dν : GradedDerivative σ false)
    (aμ aν c : A)
    (haμ : s.d aμ = -dμ.d c) (haν : s.d aν = -dν.d c)
    (hμ : s.d (dμ.d aν) = dμ.d (s.d aν))
    (hν : s.d (dν.d aμ) = dν.d (s.d aμ))
    (hpartials : dμ.d (dν.d c) = dν.d (dμ.d c)) :
    s.d (dμ.d aν - dν.d aμ) = 0 := by
  rw [map_sub, hμ, hν, haμ, haν, map_neg, map_neg, hpartials, sub_self]

/-- Squaring an odd derivation cancels the two mixed terms.  Consequently
nilpotence proved on the field generators extends to their polynomial
algebra; it need not be postulated a second time on composite expressions. -/
theorem odd_derivative_square_leibniz (s : GradedDerivative σ true) (x y : A) :
    s.d (s.d (x * y)) = s.d (s.d x) * y + x * s.d (s.d y) := by
  rw [s.leibniz, if_pos rfl, map_add, s.leibniz, s.leibniz,
    if_pos rfl, if_pos rfl, s.homogeneous]
  simp only [koszulSign, ite_true, neg_one_smul, neg_mul]
  abel_nf
  rw [σ.involutive x]

theorem brst_generator_nilpotence_extends
    (s : GradedDerivative σ true) (generators : Set A)
    (hgenerators : ∀ x ∈ generators, s.d (s.d x) = 0)
    {f : A} (hf : f ∈ Algebra.adjoin ℚ generators) :
    s.d (s.d f) = 0 := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact hgenerators x hx
  | algebraMap r => rw [gradedDerivative_algebraMap, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | mul x y _ _ hx hy => rw [odd_derivative_square_leibniz, hx, hy,
      zero_mul, mul_zero, add_zero]

theorem brst_generator_nilpotence_extends_to_completion
    [TopologicalSpace A] [T2Space A]
    (s : GradedDerivative σ true) (generators : Set A)
    (hgenerators : ∀ x ∈ generators, s.d (s.d x) = 0)
    (hdense : Dense (Algebra.adjoin ℚ generators : Set A))
    (hs : Continuous s.d) (f : A) : s.d (s.d f) = 0 := by
  have he := Continuous.ext_on hdense (hs.comp hs) continuous_const
    (fun x hx => brst_generator_nilpotence_extends s generators hgenerators hx)
  exact congrFun he f

end UV
