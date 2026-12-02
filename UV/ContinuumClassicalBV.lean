import UV.ContinuumNielsenCoefficient
import UV.ContinuumLegendreAdmission

/-! The direct classical master equation on the admitted weak continuum
functional domain.  The signed action and its BRST invariance are actual
expressions; a coordinate chain rule is extended from generators rather
than assumed on the action. -/

noncomputable section
open MeasureTheory

namespace UV

variable {A : Type*} [Ring A] [Algebra ℚ A] {σ : GradingInvolution A}

theorem canonical_half_master_density_brst
    (hA : SupercommutativeGrading σ) {p : Bool}
    (d : GradedDerivative σ p) (da : GradedDerivative σ (!p))
    (Γ v : A) (hΓ : σ.parity Γ = Γ)
    (hv : σ.parity v = koszulSign (!p) • v)
    (hda : da.d Γ = koszulSign p • v) :
    rightGradedDerivative d Γ * da.d Γ = v * d.d Γ := by
  rw [rightGradedDerivative_of_even _ hΓ, hda, smul_mul_assoc,
    mul_smul_comm, smul_smul, koszulSign_square, one_smul]
  have hd := gradedDerivative_homogeneous_value (p := false) d
    (by simpa [koszulSign] using hΓ)
  cases p
  · have hc := hA.commute false (d.d Γ) (by simpa [koszulSign] using hd) v
    simpa only [Bool.false_eq_true, ite_false] using hc
  · have hc := hA.commute false v (by simpa [koszulSign] using hv) (d.d Γ)
    simpa only [Bool.false_eq_true, ite_false] using hc.symm

section Continuum

variable {X : Type*} [MeasurableSpace X]
  [Algebra ℝ A] [TopologicalSpace A] [SeparatingDual ℝ A]
  [IsTopologicalRing A] [T2Space A]

/-- The continuum chain rule and the canonical signed antifield derivative
identify the half-master functional with the actual BRST variation. -/
theorem continuum_classical_master_variation
    (μ : Measure X) (ε : X → Bool)
    (d : ∀ x, GradedDerivative σ (ε x))
    (da : ∀ x, GradedDerivative σ (!(ε x)))
    (hA : SupercommutativeGrading σ) (s : GradedDerivative σ true)
    (φ : X → A) (hφ : ∀ x, σ.parity (φ x) = koszulSign (ε x) • φ x)
    (Γ : A) (hΓ : σ.parity Γ = Γ)
    (haf : ∀ x, (da x).d Γ = koszulSign (ε x) • s.d (φ x))
    (hI : ∀ f, WeakIntegrable μ (fun x => s.d (φ x) * (d x).d f))
    (generators : Set A) (hdense : Dense (Algebra.adjoin ℚ generators : Set A))
    (hcoord : ∀ f ∈ generators,
      s.d f = weakIntegral μ (fun x => s.d (φ x) * (d x).d f))
    (hs : Continuous s.d)
    (hjac : Continuous (fun f => weakIntegral μ (fun x => s.d (φ x) * (d x).d f))) :
    (1 / 2 : ℚ) • continuumCanonicalBracket μ ε d da Γ Γ = s.d Γ := by
  have hv (x) : σ.parity (s.d (φ x)) = koszulSign (!(ε x)) • s.d (φ x) := by
    have h := gradedDerivative_homogeneous_value s (hφ x)
    simpa only [Bool.true_xor] using h
  have he (x) : rightGradedDerivative (d x) Γ * (da x).d Γ = s.d (φ x) * (d x).d Γ :=
    canonical_half_master_density_brst hA (d x) (da x) Γ _ hΓ (hv x) (haf x)
  have hhalfI : WeakIntegrable μ (fun x => rightGradedDerivative (d x) Γ * (da x).d Γ) := by
    simpa only [he] using hI Γ
  have hchain := weak_continuum_chain_rule_on_completion μ d hA (AlgHom.id ℚ A)
    (fun _ => rfl) s (zeroGradedDerivative σ true) (fun x => s.d (φ x))
    (by intro x; simpa only [Bool.true_xor] using hv x)
    (by simpa only [AlgHom.id_apply] using hI) generators hdense
    (by intro f hf; simpa only [AlgHom.id_apply, weakJacobianIntegral,
      zeroGradedDerivative, LinearMap.zero_apply, add_zero] using hcoord f hf)
    hs hjac continuous_const Γ
  simp only [AlgHom.id_apply, zeroGradedDerivative, LinearMap.zero_apply,
    add_zero, weakJacobianIntegral] at hchain
  rw [continuum_canonical_half_master μ ε d da hA hΓ hhalfI]
  simpa only [he] using hchain.symm

omit [IsTopologicalRing A] [T2Space A] in
/-- Differentiating the signed weak-integral BV term produces its actual
antifield variation.  Canonical kernel evaluation can now be substituted
into the right side, without assuming any master equation. -/
theorem continuum_BV_antifield_variation
    {p : Bool} (μ : Measure X) (ε : X → Bool) (s : ClosedBRST σ)
    (D : GradedDerivative σ p) (LD : A →L[ℝ] A) (hLD : ∀ f, LD f = D.d f)
    (S0 Ψ : A) (φ af : X → A)
    (hS0 : D.d S0 = 0) (hΨ : D.d (s.derivative.d Ψ) = 0)
    (hvar : ∀ x, D.d (s.derivative.d (φ x)) = 0)
    (hI : WeakIntegrable μ (fun x => koszulSign (ε x) •
      (af x * s.derivative.d (φ x)))) :
    D.d (continuumBVAction μ s ε S0 Ψ φ af) =
      weakIntegral μ (fun x => koszulSign (ε x) • (D.d (af x) * s.derivative.d (φ x))) := by
  rw [continuumBVAction, map_add, map_add, hS0, hΨ, zero_add, zero_add,
    weakIntegral_gradedDerivative μ D LD hLD hI]
  apply weakIntegral_congr
  intro x
  rw [map_smul, D.leibniz, hvar, mul_zero, add_zero]

/-- Direct classical CME for the constructed continuum BV action.  Gauge
invariance, the off-shell differential and the canonical coordinate domain
are the source inputs.  A formal quantum master series is not required. -/
theorem continuum_BV_classical_master
    (μ : Measure X) (ε : X → Bool)
    (d : ∀ x, GradedDerivative σ (ε x))
    (da : ∀ x, GradedDerivative σ (!(ε x)))
    (hA : SupercommutativeGrading σ) (s : ClosedBRST σ)
    (Ls Lσ : A →L[ℝ] A)
    (hLs : ∀ f, Ls f = s.derivative.d f) (hLσ : ∀ f, Lσ f = σ.parity f)
    (S0 Ψ : A) (φ af : X → A)
    (hS0 : σ.parity S0 = S0) (hΨ : σ.parity Ψ = -Ψ)
    (hSinv : s.derivative.d S0 = 0) (hafInert : ∀ x, s.derivative.d (af x) = 0)
    (hφ : ∀ x, σ.parity (φ x) = koszulSign (ε x) • φ x)
    (hafParity : ∀ x, σ.parity (af x) = koszulSign (!(ε x)) • af x)
    (hAfI : WeakIntegrable μ (fun x => koszulSign (ε x) •
      (af x * s.derivative.d (φ x))))
    (haf : ∀ x, (da x).d (continuumBVAction μ s ε S0 Ψ φ af) =
      koszulSign (ε x) • s.derivative.d (φ x))
    (hI : ∀ f, WeakIntegrable μ (fun x => s.derivative.d (φ x) * (d x).d f))
    (generators : Set A) (hdense : Dense (Algebra.adjoin ℚ generators : Set A))
    (hcoord : ∀ f ∈ generators,
      s.derivative.d f = weakIntegral μ (fun x => s.derivative.d (φ x) * (d x).d f))
    (hjac : Continuous (fun f => weakIntegral μ (fun x => s.derivative.d (φ x) * (d x).d f))) :
    (1 / 2 : ℚ) • continuumCanonicalBracket μ ε d da
      (continuumBVAction μ s ε S0 Ψ φ af) (continuumBVAction μ s ε S0 Ψ φ af) = 0 := by
  have hActionEven := continuum_bv_action_even μ s Lσ hLσ ε S0 Ψ φ af hS0 hΨ hφ hafParity hAfI
  have hs : Continuous s.derivative.d := by
    have he : (s.derivative.d : A → A) = Ls := funext (fun f => (hLs f).symm)
    rw [he]
    exact Ls.continuous
  rw [continuum_classical_master_variation μ ε d da hA s.derivative φ hφ _ hActionEven
    haf hI generators hdense hcoord hs hjac]
  exact continuum_bv_action_brst_invariant μ s Ls hLs ε S0 Ψ φ af hSinv hafInert hAfI

end Continuum

end UV
