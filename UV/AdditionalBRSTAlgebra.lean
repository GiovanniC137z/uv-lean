import UV.FormalBRST
import UV.LegendreBRST

/-! Additional source algebra: the kinetic/cubic/quartic BRST hierarchy,
the odd gauge-fermion expansion, and the ordered ghost inverse. These are
algebraic identities on the source's admitted common domains, not existence
theorems for interacting measures or completed vertex bounds. -/

noncomputable section
open scoped BigOperators

namespace UV

/-- The actual coefficientwise action of s0 + g s1 on a formal action. -/
def couplingBRSTVariation {A : Type*} [Ring A] [Algebra ℚ A]
    (s₀ s₁ : A →ₗ[ℚ] A) (S : PowerSeries A) : PowerSeries A :=
  formalLinearMap s₀ S + PowerSeries.X * formalLinearMap s₁ S

theorem couplingBRSTVariation_zero_coefficient {A : Type*} [Ring A] [Algebra ℚ A]
    (s₀ s₁ : A →ₗ[ℚ] A) (S : PowerSeries A) :
    PowerSeries.coeff 0 (couplingBRSTVariation s₀ s₁ S) = s₀ (PowerSeries.coeff 0 S) := by
  simp only [couplingBRSTVariation, map_add, PowerSeries.coeff_zero_X_mul, add_zero]
  exact formalLinearMap_coeff s₀ S 0

theorem couplingBRSTVariation_succ_coefficient {A : Type*} [Ring A] [Algebra ℚ A]
    (s₀ s₁ : A →ₗ[ℚ] A) (S : PowerSeries A) (n : ℕ) :
    PowerSeries.coeff (n + 1) (couplingBRSTVariation s₀ s₁ S) =
      s₀ (PowerSeries.coeff (n + 1) S) + s₁ (PowerSeries.coeff n S) := by
  simp [couplingBRSTVariation, PowerSeries.coeff_succ_X_mul]

/-- Formal invariance is equivalent to the full vertex recursion; the
displayed quadratic/cubic/quartic conditions are its first three instances. -/
theorem coupling_BRST_hierarchy_iff {A : Type*} [Ring A] [Algebra ℚ A]
    (s₀ s₁ : A →ₗ[ℚ] A) (S : PowerSeries A) :
    couplingBRSTVariation s₀ s₁ S = 0 ↔
      s₀ (PowerSeries.coeff 0 S) = 0 ∧
      ∀ n, s₀ (PowerSeries.coeff (n + 1) S) = -s₁ (PowerSeries.coeff n S) := by
  rw [← PowerSeries.forall_coeff_eq_zero]
  constructor
  · intro h
    refine ⟨?_, fun n => ?_⟩
    · simpa only [couplingBRSTVariation_zero_coefficient] using h 0
    · exact eq_neg_of_add_eq_zero_left (by
        simpa only [couplingBRSTVariation_succ_coefficient] using h (n + 1))
  · rintro ⟨h0, hs⟩ n
    cases n with
    | zero => simpa only [couplingBRSTVariation_zero_coefficient] using h0
    | succ n => rw [couplingBRSTVariation_succ_coefficient, hs n, neg_add_cancel]

theorem quadratic_vertex_hierarchy {A : Type*} [Ring A] [Algebra ℚ A]
    (s₀ s₁ : A →ₗ[ℚ] A) (S : PowerSeries A)
    (hinvariant : couplingBRSTVariation s₀ s₁ S = 0) :
    s₀ (PowerSeries.coeff 0 S) = 0 ∧
      s₀ (PowerSeries.coeff 1 S) = -s₁ (PowerSeries.coeff 0 S) ∧
      s₀ (PowerSeries.coeff 2 S) = -s₁ (PowerSeries.coeff 1 S) := by
  obtain ⟨h0, hs⟩ := (coupling_BRST_hierarchy_iff s₀ s₁ S).mp hinvariant
  exact ⟨h0, hs 0, hs 1⟩

/-- A change of the quadratic action cannot keep the cubic term fixed
unless its s1 variation vanishes. The condition is derived from both actions. -/
theorem unchanged_cubic_requires_closed_quadratic_difference
    {A : Type*} [Ring A] [Algebra ℚ A] (s₀ s₁ : A →ₗ[ℚ] A)
    (S T : PowerSeries A)
    (hS : couplingBRSTVariation s₀ s₁ S = 0)
    (hT : couplingBRSTVariation s₀ s₁ T = 0)
    (hcubic : PowerSeries.coeff 1 S = PowerSeries.coeff 1 T) :
    s₁ (PowerSeries.coeff 0 S - PowerSeries.coeff 0 T) = 0 := by
  obtain ⟨_, hS1, _⟩ := quadratic_vertex_hierarchy s₀ s₁ S hS
  obtain ⟨_, hT1, _⟩ := quadratic_vertex_hierarchy s₀ s₁ T hT
  rw [hcubic, hT1] at hS1
  rw [map_sub, neg_inj.mp hS1, sub_self]

/-- The source's left-odd-derivative sign is retained in the gauge-fixing
fermion expansion. The real parameter and H are BRST inert. -/
theorem hyper_gauge_fermion_expansion {A : Type*} [Ring A] [Algebra ℚ A] [Algebra ℝ A]
    {σ : GradingInvolution A} (D : GradedDerivative σ true)
    (antighost B H F : A) (ζ : ℝ)
    (hbar : D.d antighost = B) (hbarParity : σ.parity antighost = -antighost)
    (hH : D.d H = 0) (hHParity : σ.parity H = H) (hB : D.d B = 0)
    (hζ : D.d (algebraMap ℝ A (ζ / 2)) = 0) :
    D.d (antighost * H * (F - algebraMap ℝ A (ζ / 2) * B)) =
      B * H * F - algebraMap ℝ A (ζ / 2) * (B * H * B) - antighost * H * D.d F := by
  rw [D.leibniz, D.leibniz, hbar, hH, map_mul, hbarParity, hHParity]
  simp only [ite_true, mul_zero, add_zero, map_sub, D.leibniz, hζ, hB,
    zero_mul, sub_zero]
  have hcomm : B * H * (algebraMap ℝ A (ζ / 2)) =
      algebraMap ℝ A (ζ / 2) * (B * H) :=
    (Algebra.commutes (R := ℝ) (A := A) (ζ / 2) (B * H)).symm
  rw [mul_sub, ← mul_assoc (B * H), hcomm]
  noncomm_ring

/-- The two-sided inverse has the source's specified order. No commutation
between the background multiplier and the ghost operator is assumed. -/
theorem ordered_ghost_inverse {A : Type*} [Monoid A]
    (H Φ M MInv : A)
    (hH : H * Φ = 1) (hΦ : Φ * H = 1)
    (hM : M * MInv = 1) (hMInv : MInv * M = 1) :
    (H * M) * (MInv * Φ) = 1 ∧ (MInv * Φ) * (H * M) = 1 := by
  constructor
  · calc
      (H * M) * (MInv * Φ) = H * (M * MInv) * Φ := by simp only [mul_assoc]
      _ = 1 := by rw [hM, mul_one, hH]
  · calc
      (MInv * Φ) * (H * M) = MInv * (Φ * H) * M := by simp only [mul_assoc]
      _ = 1 := by rw [hΦ, mul_one, hMInv]

end UV
