import UV.FormalBRSTLog
import UV.AdditionalCarrierCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Algebra.Star.Module

/-! Reality of the admitted Lorentzian partition, connected generator and
Legendre expression.  Local logarithm branches are paired by conjugation;
the same principal-log branch is not silently imposed on both characters.
The coefficient algebra may contain the full Grassmann algebra. -/

noncomputable section

namespace UV

variable {A : Type*} [Ring A] [Algebra ℚ A] [StarRing A]

theorem star_formalExpCoefficient (X : A) (n : ℕ) :
    star (formalExpCoefficient X n) = formalExpCoefficient (star X) n := by
  simp only [formalExpCoefficient, star_rat_smul, star_pow]

theorem star_completedBRSTExp
    [TopologicalSpace A] [T2Space A] [ContinuousStar A]
    (X : A) (hexp : Summable (formalExpCoefficient X)) :
    star (completedBRSTExp X) = completedBRSTExp (star X) := by
  have h := hexp.map_tsum (starAddEquiv : A ≃+ A).toAddMonoidHom continuous_star
  change star (∑' n, formalExpCoefficient X n) = ∑' n, star (formalExpCoefficient X n) at h
  simpa only [completedBRSTExp, star_formalExpCoefficient] using h

/-- Source, measure and contour conjugation are represented by an actual
intertwining of the two admitted expectation maps. -/
theorem lorentzian_partition_character_conjugation
    [TopologicalSpace A] [T2Space A] [ContinuousStar A]
    {B : Type*} [Ring B] [Algebra ℚ B] [StarRing B]
    (Eplus Eminus : A →ₗ[ℚ] B) (Xplus Xminus : A)
    (hX : Xminus = star Xplus)
    (hmeasure : ∀ f, star (Eplus f) = Eminus (star f))
    (hexp : Summable (formalExpCoefficient Xplus)) :
    star (completedBRSTPartition Eplus Xplus) = completedBRSTPartition Eminus Xminus := by
  rw [completedBRSTPartition, completedBRSTPartition, hmeasure,
    star_completedBRSTExp Xplus hexp, hX]

variable [Algebra ℂ A] [StarModule ℂ A]

/-- A local logarithm with a declared value `ell` at the nonzero scalar
center `c`.  The source branch prescription supplies exp(ell)=c. -/
def compatibleBranchLog [TopologicalSpace A] (ell c : ℂ) (b : A) : A :=
  algebraMap ℂ A ell + ∑' n, localBodyLogTerm c b n

theorem star_localBodyLogTerm (c : ℂ) (b : A) (n : ℕ) :
    star (localBodyLogTerm c b n) = localBodyLogTerm (star c) (star b) n := by
  simp only [localBodyLogTerm, star_rat_smul, star_pow, star_sub, star_mul,
    star_one, ← algebraMap_star_comm, star_inv₀]
  rw [← (Algebra.commutes (R := ℂ) (star c)⁻¹ (star b))]

theorem compatible_branch_log_conjugation
    [TopologicalSpace A] [T2Space A] [ContinuousStar A]
    (ell c : ℂ) (b : A) (hlog : Summable (localBodyLogTerm c b)) :
    star (compatibleBranchLog ell c b) =
      compatibleBranchLog (star ell) (star c) (star b) := by
  have h := hlog.map_tsum (starAddEquiv : A ≃+ A).toAddMonoidHom continuous_star
  change star (∑' n, localBodyLogTerm c b n) = ∑' n, star (localBodyLogTerm c b n) at h
  rw [compatibleBranchLog, star_add, ← algebraMap_star_comm, h]
  simp only [star_localBodyLogTerm, compatibleBranchLog]

omit [StarRing A] [StarModule ℂ A] in
theorem compatible_branch_log_at_center
    [TopologicalSpace A] [T2Space A] (ell c : ℂ) (hc : c ≠ 0) :
    compatibleBranchLog ell c (algebraMap ℂ A c) = algebraMap ℂ A ell := by
  have ht (n : ℕ) : localBodyLogTerm c (algebraMap ℂ A c) n = 0 := by
    rw [localBodyLogTerm, ← map_mul, inv_mul_cancel₀ hc, map_one, sub_self]
    simp
  simp only [compatibleBranchLog, ht, tsum_zero, add_zero]

section PairBasics

omit [Algebra ℚ A] [Algebra ℂ A] [StarModule ℂ A]

/-- The total carrier involution exchanges the two full graded characters. -/
def gradedCarrierReality (z : A × A) : A × A := (star z.2, star z.1)

theorem gradedCarrierReality_involutive (z : A × A) :
    gradedCarrierReality (gradedCarrierReality z) = z := by
  simp [gradedCarrierReality]

theorem gradedCarrierReality_add (z w : A × A) :
    gradedCarrierReality (z + w) = gradedCarrierReality z + gradedCarrierReality w := by
  ext <;> simp [gradedCarrierReality]

theorem gradedCarrierReality_neg (z : A × A) :
    gradedCarrierReality (-z) = -gradedCarrierReality z := by
  ext <;> simp [gradedCarrierReality]

theorem gradedCarrierReality_sub (z w : A × A) :
    gradedCarrierReality (z - w) = gradedCarrierReality z - gradedCarrierReality w := by
  ext <;> simp [gradedCarrierReality]

theorem gradedCarrierReality_mul (z w : A × A) :
    gradedCarrierReality (z * w) = gradedCarrierReality w * gradedCarrierReality z := by
  ext <;> simp [gradedCarrierReality, star_mul]

theorem graded_carrier_partition_reality (zplus zminus : A)
    (h : star zplus = zminus) : gradedCarrierReality (zplus, zminus) = (zplus, zminus) := by
  ext
  · change star zminus = zplus
    rw [← h, star_star]
  · exact h

end PairBasics

omit [Algebra ℚ A] in
theorem star_central_minus_i (z : A) :
    star (-(algebraMap ℂ A Complex.I) * z) = algebraMap ℂ A Complex.I * star z := by
  rw [star_mul, star_neg, ← algebraMap_star_comm]
  simp only [Complex.star_def, map_neg, Complex.conj_I, neg_neg]
  exact (Algebra.commutes Complex.I (star z)).symm

/-- W=-i Log(Z/N) is anti-fixed after the two actual branch logarithms are
paired by conjugation.  No homogeneous carrier parity is asserted. -/
theorem graded_lorentzian_connected_reality
    [TopologicalSpace A] [T2Space A] [ContinuousStar A]
    (ell c : ℂ) (zplus zminus : A) (hz : star zplus = zminus)
    (hlog : Summable (localBodyLogTerm c zplus)) :
    gradedCarrierReality
      (-(algebraMap ℂ A Complex.I) * compatibleBranchLog ell c zplus,
       -(algebraMap ℂ A Complex.I) * compatibleBranchLog (star ell) (star c) zminus) =
      - (-(algebraMap ℂ A Complex.I) * compatibleBranchLog ell c zplus,
         -(algebraMap ℂ A Complex.I) * compatibleBranchLog (star ell) (star c) zminus) := by
  have hl : star (compatibleBranchLog ell c zplus) =
      compatibleBranchLog (star ell) (star c) zminus := by
    rw [compatible_branch_log_conjugation ell c zplus hlog, hz]
  have hl' : star (compatibleBranchLog (star ell) (star c) zminus) =
      compatibleBranchLog ell c zplus := by rw [← hl, star_star]
  apply Prod.ext
  · change star (-(algebraMap ℂ A Complex.I) *
      compatibleBranchLog (star ell) (star c) zminus) =
        -(-(algebraMap ℂ A Complex.I) * compatibleBranchLog ell c zplus)
    rw [star_central_minus_i, hl', neg_mul, neg_neg]
  · change star (-(algebraMap ℂ A Complex.I) * compatibleBranchLog ell c zplus) =
      -(-(algebraMap ℂ A Complex.I) * compatibleBranchLog (star ell) (star c) zminus)
    rw [star_central_minus_i, hl, neg_mul, neg_neg]

omit [Algebra ℚ A] [Algebra ℂ A] [StarModule ℂ A] in
/-- The Lorentzian Legendre subtraction preserves anti-reality.  The
source unit is central, and its anti-reality is used explicitly. -/
theorem graded_lorentzian_legendre_reality
    (W aSource pairing : A × A)
    (hW : gradedCarrierReality W = -W)
    (ha : gradedCarrierReality aSource = -aSource)
    (hp : gradedCarrierReality pairing = pairing)
    (hcomm : Commute aSource pairing) :
    gradedCarrierReality (W - aSource * pairing) = -(W - aSource * pairing) := by
  rw [gradedCarrierReality_sub, gradedCarrierReality_mul, hW, ha, hp, mul_neg,
    ← hcomm.eq]
  abel

/-- The anti-fixed bosonic bodies are exactly the real span of the central
imaginary unit and the carrier generator. -/
theorem carrier_anti_fixed_real_span (z : Carrier.Algebra) :
    Carrier.reality z = -z ↔
      ∃ (r s : ℝ), z = Carrier.carrierScalar (Complex.I * r) +
        Carrier.generator * Carrier.carrierScalar s := by
  constructor
  · intro h
    have hs := congrArg Prod.snd h
    change star z.1 = -z.2 at hs
    refine ⟨z.1.im, z.1.re, ?_⟩
    apply Prod.ext
    · apply Complex.ext <;> simp [Carrier.carrierScalar, Carrier.generator]
    · have hz : z.2 = -star z.1 := by rw [hs, neg_neg]
      rw [hz]
      apply Complex.ext <;> simp [Carrier.carrierScalar, Carrier.generator]
  · rintro ⟨r, s, rfl⟩
    apply Prod.ext <;> apply Complex.ext <;>
      simp [Carrier.reality, Carrier.carrierScalar, Carrier.generator]

end UV
