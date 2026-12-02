import UV.GradedLorentzianReality

/-! The source's actual graded anti-involution.  Its homogeneous product
law contains the Koszul sign.  The even multiplication law needed by the
physical functionals is derived from that law and the parity decomposition;
an ordinary StarRing on the full Grassmann algebra is not assumed. -/

noncomputable section

namespace UV

variable {A : Type*} [Ring A] [Algebra ℚ A]

structure PhysicalGradedConjugation (σ : GradingInvolution A) where
  conjugate : A →ₗ[ℚ] A
  involutive : Function.Involutive conjugate
  parity : ∀ x, conjugate (σ.parity x) = σ.parity (conjugate x)
  graded_reverse : ∀ p q x y,
    σ.parity x = koszulSign p • x → σ.parity y = koszulSign q • y →
    conjugate (x * y) = koszulSign (p && q) • (conjugate y * conjugate x)

variable {σ : GradingInvolution A}

def grassmannEvenPart (x : A) : A := (1 / 2 : ℚ) • (x + σ.parity x)
def grassmannOddPart (x : A) : A := (1 / 2 : ℚ) • (x - σ.parity x)

theorem grassmann_parity_decomposition (x : A) :
    grassmannEvenPart (σ := σ) x + grassmannOddPart (σ := σ) x = x := by
  rw [grassmannEvenPart, grassmannOddPart, ← smul_add]
  have h : x + σ.parity x + (x - σ.parity x) = (2 : ℚ) • x := by rw [two_smul]; abel
  rw [h, smul_smul]
  norm_num

theorem grassmann_even_part_parity (x : A) :
    σ.parity (grassmannEvenPart (σ := σ) x) = grassmannEvenPart (σ := σ) x := by
  simp only [grassmannEvenPart, map_smul, map_add]
  rw [σ.involutive x]
  rw [add_comm]

theorem grassmann_odd_part_parity (x : A) :
    σ.parity (grassmannOddPart (σ := σ) x) = -grassmannOddPart (σ := σ) x := by
  simp only [grassmannOddPart, map_smul, map_sub, ← smul_neg]
  rw [σ.involutive x]
  congr 1
  abel

theorem physical_graded_conjugation_even_left
    (q : PhysicalGradedConjugation σ) {x : A} (hx : σ.parity x = x) (y : A) :
    q.conjugate (x * y) = q.conjugate y * q.conjugate x := by
  have he := q.graded_reverse false false x (grassmannEvenPart (σ := σ) y)
    (by simpa [koszulSign] using hx)
    (by simpa [koszulSign] using grassmann_even_part_parity (σ := σ) y)
  have ho := q.graded_reverse false true x (grassmannOddPart (σ := σ) y)
    (by simpa [koszulSign] using hx)
    (by simpa [koszulSign] using grassmann_odd_part_parity (σ := σ) y)
  simp only [Bool.false_and, koszulSign, Bool.false_eq_true, ite_false, one_smul] at he ho
  calc
    q.conjugate (x * y) = q.conjugate (x * (grassmannEvenPart (σ := σ) y +
        grassmannOddPart (σ := σ) y)) := by rw [grassmann_parity_decomposition]
    _ = q.conjugate (grassmannEvenPart (σ := σ) y) * q.conjugate x +
        q.conjugate (grassmannOddPart (σ := σ) y) * q.conjugate x := by
      rw [mul_add, map_add, he, ho]
    _ = q.conjugate y * q.conjugate x := by rw [← add_mul, ← map_add, grassmann_parity_decomposition]

variable [Algebra ℂ A]

theorem physical_graded_conjugation_one (q : PhysicalGradedConjugation σ)
    (hscalar : ∀ z : ℂ, q.conjugate (algebraMap ℂ A z) = algebraMap ℂ A (star z)) :
    q.conjugate 1 = 1 := by simpa only [map_one, star_one] using hscalar 1

theorem physical_graded_conjugation_even_power
    (q : PhysicalGradedConjugation σ)
    (hscalar : ∀ z : ℂ, q.conjugate (algebraMap ℂ A z) = algebraMap ℂ A (star z))
    {x : A} (hx : σ.parity x = x) (n : ℕ) :
    q.conjugate (x ^ n) = q.conjugate x ^ n := by
  induction n with
  | zero => simpa only [pow_zero] using physical_graded_conjugation_one q hscalar
  | succ n ih =>
      rw [pow_succ, physical_graded_conjugation_even_left q (by rw [map_pow, hx]), ih, pow_succ']

theorem physical_graded_exponential_conjugation
    [TopologicalSpace A] [T2Space A]
    (q : PhysicalGradedConjugation σ) (hq : Continuous q.conjugate)
    (hscalar : ∀ z : ℂ, q.conjugate (algebraMap ℂ A z) = algebraMap ℂ A (star z))
    {exponent : A} (heven : σ.parity exponent = exponent)
    (hexp : Summable (formalExpCoefficient exponent)) :
    q.conjugate (completedBRSTExp exponent) = completedBRSTExp (q.conjugate exponent) := by
  have h := hexp.map_tsum q.conjugate.toAddMonoidHom hq
  change q.conjugate (∑' n, formalExpCoefficient exponent n) =
    ∑' n, q.conjugate (formalExpCoefficient exponent n) at h
  simp only [formalExpCoefficient, map_smul, physical_graded_conjugation_even_power q hscalar heven] at h
  exact h

theorem physical_graded_partition_conjugation
    [TopologicalSpace A] [T2Space A]
    {B : Type*} [Ring B] [Algebra ℚ B] {σB : GradingInvolution B}
    (qA : PhysicalGradedConjugation σ) (qB : PhysicalGradedConjugation σB)
    (hq : Continuous qA.conjugate)
    (hscalar : ∀ z : ℂ, qA.conjugate (algebraMap ℂ A z) = algebraMap ℂ A (star z))
    (Eplus Eminus : A →ₗ[ℚ] B) (Xplus Xminus : A)
    (heven : σ.parity Xplus = Xplus) (hX : Xminus = qA.conjugate Xplus)
    (hmeasure : ∀ f, qB.conjugate (Eplus f) = Eminus (qA.conjugate f))
    (hexp : Summable (formalExpCoefficient Xplus)) :
    qB.conjugate (completedBRSTPartition Eplus Xplus) = completedBRSTPartition Eminus Xminus := by
  rw [completedBRSTPartition, completedBRSTPartition, hmeasure,
    physical_graded_exponential_conjugation qA hq hscalar heven hexp, hX]

theorem physical_graded_log_term_conjugation
    (q : PhysicalGradedConjugation σ)
    (hscalar : ∀ z : ℂ, q.conjugate (algebraMap ℂ A z) = algebraMap ℂ A (star z))
    (hparity : ∀ z : ℂ, σ.parity (algebraMap ℂ A z) = algebraMap ℂ A z)
    {b : A} (hb : σ.parity b = b) (c : ℂ) (n : ℕ) :
    q.conjugate (localBodyLogTerm c b n) = localBodyLogTerm (star c) (q.conjugate b) n := by
  have hy : σ.parity (algebraMap ℂ A c⁻¹ * b - 1) = algebraMap ℂ A c⁻¹ * b - 1 := by
    rw [map_sub, map_mul, hparity, hb, map_one]
  rw [localBodyLogTerm, map_smul, physical_graded_conjugation_even_power q hscalar hy,
    map_sub, physical_graded_conjugation_even_left q (hparity c⁻¹),
    hscalar, physical_graded_conjugation_one q hscalar, star_inv₀]
  rw [← Algebra.commutes (R := ℂ) (star c)⁻¹ (q.conjugate b)]
  rfl

theorem physical_graded_branch_log_conjugation
    [TopologicalSpace A] [T2Space A]
    (q : PhysicalGradedConjugation σ) (hq : Continuous q.conjugate)
    (hscalar : ∀ z : ℂ, q.conjugate (algebraMap ℂ A z) = algebraMap ℂ A (star z))
    (hparity : ∀ z : ℂ, σ.parity (algebraMap ℂ A z) = algebraMap ℂ A z)
    (ell c : ℂ) {b : A} (hb : σ.parity b = b)
    (hlog : Summable (localBodyLogTerm c b)) :
    q.conjugate (compatibleBranchLog ell c b) =
      compatibleBranchLog (star ell) (star c) (q.conjugate b) := by
  have h := hlog.map_tsum q.conjugate.toAddMonoidHom hq
  change q.conjugate (∑' n, localBodyLogTerm c b n) =
    ∑' n, q.conjugate (localBodyLogTerm c b n) at h
  rw [compatibleBranchLog, map_add, hscalar, h]
  simp only [physical_graded_log_term_conjugation q hscalar hparity hb, compatibleBranchLog]

def physicalCarrierReality (q : PhysicalGradedConjugation σ) (z : A × A) : A × A :=
  (q.conjugate z.2, q.conjugate z.1)

omit [Algebra ℂ A] in
theorem physical_graded_carrier_partition_reality
    (q : PhysicalGradedConjugation σ) (zplus zminus : A)
    (hz : q.conjugate zplus = zminus) :
    physicalCarrierReality q (zplus, zminus) = (zplus, zminus) := by
  apply Prod.ext
  · change q.conjugate zminus = zplus
    rw [← hz, q.involutive]
  · exact hz

theorem physical_graded_conjugation_minus_i
    (q : PhysicalGradedConjugation σ)
    (hscalar : ∀ z : ℂ, q.conjugate (algebraMap ℂ A z) = algebraMap ℂ A (star z))
    (hparity : ∀ z : ℂ, σ.parity (algebraMap ℂ A z) = algebraMap ℂ A z) (z : A) :
    q.conjugate (-(algebraMap ℂ A Complex.I) * z) = algebraMap ℂ A Complex.I * q.conjugate z := by
  rw [physical_graded_conjugation_even_left q (by rw [map_neg, hparity]),
    map_neg, hscalar]
  simp only [Complex.star_def, Complex.conj_I, map_neg, neg_neg]
  exact (Algebra.commutes Complex.I (q.conjugate z)).symm

theorem physical_graded_connected_reality
    [TopologicalSpace A] [T2Space A]
    (q : PhysicalGradedConjugation σ) (hq : Continuous q.conjugate)
    (hscalar : ∀ z : ℂ, q.conjugate (algebraMap ℂ A z) = algebraMap ℂ A (star z))
    (hparity : ∀ z : ℂ, σ.parity (algebraMap ℂ A z) = algebraMap ℂ A z)
    (ell c : ℂ) (zplus zminus : A) (hzEven : σ.parity zplus = zplus)
    (hz : q.conjugate zplus = zminus) (hlog : Summable (localBodyLogTerm c zplus)) :
    physicalCarrierReality q
      (-(algebraMap ℂ A Complex.I) * compatibleBranchLog ell c zplus,
       -(algebraMap ℂ A Complex.I) * compatibleBranchLog (star ell) (star c) zminus) =
    - (-(algebraMap ℂ A Complex.I) * compatibleBranchLog ell c zplus,
       -(algebraMap ℂ A Complex.I) * compatibleBranchLog (star ell) (star c) zminus) := by
  have hl : q.conjugate (compatibleBranchLog ell c zplus) =
      compatibleBranchLog (star ell) (star c) zminus := by
    rw [physical_graded_branch_log_conjugation q hq hscalar hparity ell c hzEven hlog, hz]
  have hl' : q.conjugate (compatibleBranchLog (star ell) (star c) zminus) =
      compatibleBranchLog ell c zplus := by rw [← hl, q.involutive]
  apply Prod.ext
  · change q.conjugate (-(algebraMap ℂ A Complex.I) *
      compatibleBranchLog (star ell) (star c) zminus) =
        -(-(algebraMap ℂ A Complex.I) * compatibleBranchLog ell c zplus)
    rw [physical_graded_conjugation_minus_i q hscalar hparity, hl', neg_mul, neg_neg]
  · change q.conjugate (-(algebraMap ℂ A Complex.I) * compatibleBranchLog ell c zplus) =
      -(-(algebraMap ℂ A Complex.I) * compatibleBranchLog (star ell) (star c) zminus)
    rw [physical_graded_conjugation_minus_i q hscalar hparity, hl, neg_mul, neg_neg]

omit [Algebra ℂ A] in
theorem physical_graded_legendre_reality
    (q : PhysicalGradedConjugation σ) (W aSource pairing : A × A)
    (haEven : σ.parity aSource.1 = aSource.1 ∧ σ.parity aSource.2 = aSource.2)
    (hW : physicalCarrierReality q W = -W)
    (ha : physicalCarrierReality q aSource = -aSource)
    (hp : physicalCarrierReality q pairing = pairing)
    (hcomm : Commute aSource pairing) :
    physicalCarrierReality q (W - aSource * pairing) = -(W - aSource * pairing) := by
  have hprod : physicalCarrierReality q (aSource * pairing) =
      physicalCarrierReality q pairing * physicalCarrierReality q aSource := by
    apply Prod.ext
    · exact physical_graded_conjugation_even_left q haEven.2 _
    · exact physical_graded_conjugation_even_left q haEven.1 _
  have hsub : physicalCarrierReality q (W - aSource * pairing) =
      physicalCarrierReality q W - physicalCarrierReality q (aSource * pairing) := by
    apply Prod.ext <;> exact map_sub q.conjugate _ _
  rw [hsub, hprod, hW, ha, hp, mul_neg, ← hcomm.eq]
  abel

end UV
