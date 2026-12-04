import UV.ExpandedRadialOperatorForcing
import UV.ExpandedRadialInhomogeneousEnergy

/-! Exact energy and potential-energy integrability for the actual
Green image of a continuous forcing function. -/

noncomputable section

open Set MeasureTheory
open UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped InnerProductSpace

namespace UV.ExpandedRadialOperator

private theorem continuousForcing_energy_data {c : ℝ} (hc : 0 < c)
    (f : ℝ → ℝ) (hf : Continuous f) :
    Integrable (fun r => greenGradient c f r ^ 2 + potential (3*c) r *
      greenResponse c (regularRadial f hf) r ^ 2) radialMeasure ∧
      (∫ r, greenGradient c f r ^ 2 + potential (3*c) r *
        greenResponse c (regularRadial f hf) r ^ 2 ∂radialMeasure) =
      ∫ r, greenResponse c (regularRadial f hf) r * f r ∂radialMeasure := by
  have h := UV.ExpandedRadialTipBarrier.inhomogeneous_energy_identity
    (greenResponse c (regularRadial f hf)) (greenGradient c f) f hc
    (greenResponse_continuous hc (regularRadial f hf)).continuousOn
    (greenResponse_dirichlet c (regularRadial f hf)).1
    (greenResponse_dirichlet c (regularRadial f hf)).2 hf.continuousOn
    (fun r hr => (greenResponse_differential_equation hc f hf hr).1)
    (fun r hr => (greenResponse_differential_equation hc f hf hr).2)
  simpa only [radial_measure_eq_open, IntegrableOn] using h

theorem continuousForcing_potential_integrable {c : ℝ} (hc : 0 < c)
    (f : ℝ → ℝ) (hf : Continuous f) :
    Integrable (fun r => potential (3*c) r * greenResponse c (regularRadial f hf) r ^ 2)
      radialMeasure := by
  have hP : Measurable (potential (3*c)) := by unfold potential; fun_prop
  apply (continuousForcing_energy_data hc f hf).1.mono'
    (hP.mul ((greenResponse_continuous hc (regularRadial f hf)).measurable.pow_const 2)).aestronglyMeasurable
  filter_upwards with r
  have hp : 0 ≤ potential (3*c) r := by unfold potential; positivity
  rw [Real.norm_of_nonneg (mul_nonneg hp (sq_nonneg _))]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem continuousForcing_energy {c : ℝ} (hc : 0 < c)
    (f : ℝ → ℝ) (hf : Continuous f) :
    radialEnergy c (greenResponse c (regularRadial f hf)) =
      ⟪regularRadial f hf, greenOperator hc (regularRadial f hf)⟫_ℝ := by
  have hmem : ∀ᵐ r ∂radialMeasure, r ∈ Ioo (0 : ℝ) 1 := by
    rw [radial_measure_eq_open]
    exact ae_restrict_mem measurableSet_Ioo
  unfold radialEnergy
  calc
    _ = ∫ r, greenGradient c f r ^ 2 + potential (3*c) r *
        greenResponse c (regularRadial f hf) r ^ 2 ∂radialMeasure := by
      apply integral_congr_ae
      filter_upwards [hmem] with r hr
      rw [(greenResponse_differential_equation hc f hf hr).1.deriv]
    _ = ∫ r, greenResponse c (regularRadial f hf) r * f r ∂radialMeasure :=
      (continuousForcing_energy_data hc f hf).2
    _ = _ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [regularRadial_coe f hf, greenOperator_coe hc (regularRadial f hf)]
        with r hr hs
      change greenResponse c (regularRadial f hf) r * f r =
        greenOperator hc (regularRadial f hf) r * regularRadial f hf r
      rw [hr, hs]
      rfl

end UV.ExpandedRadialOperator
