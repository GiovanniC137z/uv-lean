import UV.TrialSpectral

/-! The product rule for the contact is independent of the choice of
functional calculus. Its inputs are derivatives of the profile alone.
The affine bare factor is differentiated here, including its vanishing
mixed derivative. -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology
namespace UV.SectorPlane.Trial
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

variable {c : ℂ} {r : ℝ} {f : ℂ → ℂ}

theorem bare_mixed_zero (γ D P Q : Slots A) (m : ℝ) :
    HasDerivAt (fun t => deriv (fun s => bare γ m (vary (vary D Q t) P s)) 0) 0 0 := by
  have h (t : ℂ) :
      deriv (fun s => bare γ m (vary (vary D Q t) P s)) 0 = slash γ P :=
    (bare_deriv (vary D Q t) P γ m 0).deriv
  simp_rw [h]
  exact hasDerivAt_const (0:ℂ) (slash γ P)

theorem contact_rule (γ D P Q : Slots A) (m : ℝ)
    (U : ℂ → A) (V B : A)
    (hp : ∀ᶠ t in 𝓝 (0:ℂ), HasDerivAt
      (fun s => calcF c r f (lap (vary (vary D Q t) P s))) (U t) 0)
    (hq : HasDerivAt (fun t => calcF c r f (lap (vary D Q t))) V 0)
    (hpq : HasDerivAt U B 0) :
    HasDerivAt (fun t => deriv (fun s => dressed c r f γ m (vary (vary D Q t) P s)) 0)
      (half B (bare γ m D) + half (U 0) (slash γ Q) + half V (slash γ P)) 0 := by
  have h₁ := half_deriv hpq (bare_deriv D Q γ m 0)
  have h₂ := half_deriv hq (hasDerivAt_const (0:ℂ) (slash γ P))
  have h := h₁.add h₂
  simp only [vary_zero,show ∀ X : A, half X 0 = 0 by simp [half],add_zero] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [hp] with t ht
  simpa only [dressed,vary_zero] using
    (half_deriv ht (bare_deriv (vary D Q t) P γ m 0)).deriv

end UV.SectorPlane.Trial
