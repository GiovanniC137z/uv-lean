import UV.RigidFinishBottom
import UV.RigidFinishNeutral

/-!
# The rigid-source threshold and spectral law

This file collects the results for prop:uv-rigid-spectral-atom. The
coordinates are the real exponential-vector presentation of symmetric
Fock space (`Kernel`) and a measurable transverse orthonormal frame
(`Polarization`). The bare Hamiltonian is defined by the unshifted Bose
form graph. The bottom is established both as the infimum of Rayleigh
quotients and as the least energy admitting a sequence of unit approximate
eigenvectors. The vacuum law is characterized by its Euclidean matrix
elements. The strong orbit, existence and uniqueness of its law, and the
threshold translation are proved here without a cutoff-limit postulate.

These are results in those representations, not a construction of
polarization charts, complex Fock space, or the abstract spectral theorem.
-/

noncomputable section

open MeasureTheory Set Real Asymptotics
open scoped ENNReal RealInnerProductSpace Topology

namespace UV.RigidFinish
open UV.SectorPlane UV.ContinueRigidLaw UV.ContinueRigidThreshold

/-- Translate the excess-energy density back to the physical energy. -/
theorem shift_density (s : ℝ) (f : ℝ → ℝ≥0∞) :
    (volume.withDensity f).map (fun x => s + x) =
      volume.withDensity (fun y => f (y-s)) := by
  ext U hU
  have hm : Measurable (fun x => s + x) := by fun_prop
  rw [Measure.map_apply hm hU, withDensity_apply _ (hm hU), withDensity_apply _ hU,
    ← lintegral_indicator (hm hU), ← lintegral_indicator hU]
  have h := lintegral_add_left_eq_self (μ := (volume : Measure ℝ))
    (U.indicator (fun y => f (y-s))) s
  simpa [Set.indicator, add_comm s, add_sub_cancel_right] using h

namespace Polarization

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  (P : Polarization) (K : Kernel (Lp ℝ 2 modeMeasure) F)
  (e core : ℝ) {a : ℝ} {v : Spatial} (ha : 0 < a) (hv : ‖v‖ < 1)

/-- K₁, with the Coulomb energy included in the bare term. -/
def charged : Charged (P.modes e ha hv) (core + e^2/(8*π^2*a)) F :=
  K.hamiltonian _ _

/-- Strong solution for the specified transverse vacuum probe. -/
def chargedOrbit : Evolution (P.charged K e core ha hv) :=
  P.orbit e (K.hamiltonian_homogeneous _ _)

/-- The actual shifted generator in the Euclidean evolution has the manuscript's
explicit E* for every charge, including the zero-coupling limits. -/
theorem charged_equation (t : ℝ) (ht : 0 < t) :
    let A := P.charged K e core ha hv
    let T := P.chargedOrbit K e core ha hv
    HasDerivAt T.state (rigidThreshold core e a ‖v‖ • T.state t - A.H (T.state t)) t := by
  rw [← P.threshold e core ha hv]
  exact (P.chargedOrbit K e core ha hv).heat t ht

theorem charged_bottom (hc : 0 < core) :
    let A := P.charged K e core ha hv
    let E := rigidThreshold core e a ‖v‖
    0 < E ∧ IsGLB A.rayleigh E ∧ IsLeast A.approximateSpectrum E := by
  intro A E
  have hf : A.HasBoseForm := K.hamiltonian_form _ _
  obtain ⟨hl,hp⟩ := P.positive_bottom e hc hf
  refine ⟨hp, hl, ?_⟩
  unfold E
  rw [← P.threshold e core ha hv]
  exact A.spectral_bottom (K.hamiltonian_homogeneous _ _) hf

/-- A unique energy law defined from the vacuum heat matrix elements.
Its support lies above the threshold, including the possible threshold atom. -/
theorem charged_law :
    let T := P.chargedOrbit K e core ha hv
    let E := rigidThreshold core e a ‖v‖
    ∃! μ : Measure ℝ, P.IsLaw e T μ ∧ IsProbabilityMeasure μ ∧
      (∀ᵐ y ∂μ.map (fun x => E+x), E ≤ y) := by
  intro T E
  obtain ⟨μ,hμ,hu⟩ := P.unique_law e T
  refine ⟨μ, ⟨hμ, P.law_probability e hμ, ?_⟩, fun _ h => hu _ h.1⟩
  apply (ae_map_iff (by fun_prop) measurableSet_Ici).mpr
  filter_upwards [hμ.1] with x hx
  exact le_add_of_nonneg_right hx

/-- Both dynamical cases, in the physical energy variable E. The asymptotic
is expressed in x = E − E* exactly as in the manuscript. -/
theorem charged_edge {μ : Measure ℝ} (hμ : P.IsLaw e (P.chargedOrbit K e core ha hv) μ) :
    let E := rigidThreshold core e a ‖v‖
    let law := μ.map (fun x => E + x)
    let α := ∫ n, angularWeight e v n ∂solidAngle
    let ν := dopplerRateMeasure (angularMeasure e v) a v
    let B := 2*a/(1-‖v‖)
    let C := (2*a)^α * exp (-(∫ n, angularWeight e v n * log (doppler v n) ∂solidAngle))
    let density := fun y => gammaPoissonDensity (residual ν B) α B (y-E)
    α = e^2/(2*π^2)*(rigidArctanhRatio ‖v‖-1) ∧
      (e*‖v‖ = 0 → law = Measure.dirac E) ∧
      (e*‖v‖ ≠ 0 → 0 < α ∧ 0 < C ∧ law ≪ volume ∧ law = volume.withDensity density ∧
        (fun x ↦ (density (E+x)).toReal) ~[𝓝[>] (0 : ℝ)]
          fun x ↦ C/Gamma α * x^(α-1)) := by
  intro E law α ν B C density
  refine ⟨angular_soft_exponent_closed e hv, ?_, ?_⟩
  · intro h
    have h' : e = 0 ∨ v = 0 := by simpa using h
    unfold law
    rw [P.charged_atom e hμ h', Measure.map_dirac (by fun_prop), add_zero]
  · intro h
    obtain ⟨he,hm⟩ := mul_ne_zero_iff.mp h
    obtain ⟨hα, _, heq, hd⟩ := P.charged_density e hμ he (norm_ne_zero_iff.mp hm)
    have hden : law = volume.withDensity density := by
      unfold law density
      rw [heq, shift_density]
    refine ⟨hα, by unfold C; positivity, ?_, hden, ?_⟩
    · rw [hden]
      exact withDensity_absolutelyContinuous _ _
    · simpa [density, add_comm E, add_sub_cancel_right] using hd

end Polarization
end UV.RigidFinish
