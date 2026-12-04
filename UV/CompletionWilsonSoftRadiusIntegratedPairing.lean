import UV.CompletionWilsonSoftRadiusJointWick

/-! Connected boundary contractions under the actual physical preparation.

The Gaussian product is integrated jointly with the common return,
history and any spatial projection points. Its vacuum subtraction
uses the covariance of the same boundary source. The surviving two
contractions retain both physical transfer factors, and actual
transverse amputation leaves the literal signed line quadratures.
-/

noncomputable section
open MeasureTheory Finset Filter Set
open scoped Topology RealInnerProductSpace
open UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.WilsonCharge

namespace UV.WilsonSoft

def softRadiusCenteredBoundary {R : ℝ} (hR : 1 ≤ R)
    (Z : IntervalSlot → PhotonSample → ℝ) (g : WilsonGeometry)
    (a b : FourierBoundaryPort) (z : PhotonSample × PhotonSample) : ℝ :=
  softRadiusJointReadout R Z g z (.inr a) * softRadiusJointReadout R Z g z (.inr b) -
    softRadiusJointCovariance hR g (.inr a) (.inr b)

section Prepared

variable {S : Type} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
variable {R d : ℝ} (hR : 1 ≤ R) (hd : 0 < d)
variable (g : S → WilsonGeometry) (mg : Measurable g)
variable (depth : MeasurePreserving (fun s => (g s).1) μ (normalizedReturn d))
variable {ν : Measure PhotonSample} [IsProbabilityMeasure ν]
variable {Z : IntervalSlot → PhotonSample → ℝ} (field : IsRadiusIntervalField hR ν Z)
variable (hZ : Measurable (fun q : IntervalSlot × PhotonSample => Z q.1 q.2))

include hd mg depth field hZ

theorem soft_radius_prepared_connected_pair (a b : FourierBoundaryPort)
    (j k : Fin 4) (c e : Bool) (x y : S → Torus) (mx : Measurable x) (my : Measurable y)
    (W : S → ℂ) (mW : Measurable W) {C : ℝ} (cap : ∀ s, ‖W s‖ ≤ C) :
    let F := fun t : S × PhotonSample × PhotonSample => W t.1 *
      ((softRadiusCenteredBoundary hR Z (g t.1) a b t.2 *
        (softRadiusJointReadout R Z (g t.1) t.2 (.inl (j, c, x t.1)) *
          softRadiusJointReadout R Z (g t.1) t.2 (.inl (k, e, y t.1))) : ℝ) : ℂ)
    let G := fun s => W s * (((wilsonBoundaryTransfer (g s).1 (softRadiusEnergy R a.1) *
        wilsonBoundaryTransfer (g s).1 (softRadiusEnergy R b.1)) *
      (softRadiusBareBoundaryInterval R (g s) a (j, c, x s) *
          softRadiusBareBoundaryInterval R (g s) b (k, e, y s) +
        softRadiusBareBoundaryInterval R (g s) a (k, e, y s) *
          softRadiusBareBoundaryInterval R (g s) b (j, c, x s)) : ℝ) : ℂ)
    Integrable F (μ.prod (ν.prod ν)) ∧ Integrable G μ ∧
      (∫ t, F t ∂μ.prod (ν.prod ν)) = ∫ s, G s ∂μ := by
  intro F G
  let u : PreparedPhotonPort S := .interval j c x mx
  let v : PreparedPhotonPort S := .interval k e y my
  let ports₄ : Fin 4 → PreparedPhotonPort S := ![.boundary a, .boundary b, u, v]
  let ports₂ : Fin 2 → PreparedPhotonPort S := ![u, v]
  let F₄ := fun t : S × PhotonSample × PhotonSample => W t.1 *
    ((∏ i, softRadiusJointReadout R Z (g t.1) t.2 ((ports₄ i).read t.1) : ℝ) : ℂ)
  let F₂ := fun t : S × PhotonSample × PhotonSample => W t.1 *
    ((∏ i, softRadiusJointReadout R Z (g t.1) t.2 ((ports₂ i).read t.1) : ℝ) : ℂ)
  let K : ℝ := inner ℝ (softRadiusBoundaryTest R a.1 a.2.1 a.2.2)
    (softRadiusBoundaryTest R b.1 b.2.1 b.2.2)
  have h₄ : Integrable F₄ (μ.prod (ν.prod ν)) :=
    (soft_radius_prepared_joint_port_wick hR hd g mg depth field hZ ports₄ W mW cap).1
  have h₂ : Integrable F₂ (μ.prod (ν.prod ν)) :=
    (soft_radius_prepared_joint_port_wick hR hd g mg depth field hZ ports₂ W mW cap).1
  have eq : F = fun t => F₄ t - (K : ℂ) * F₂ t := by
    funext t
    simp only [F, F₄, F₂, ports₄, ports₂, Fin.prod_univ_succ, Fin.prod_univ_zero,
      Matrix.cons_val_zero, Matrix.cons_val_succ,
      PreparedPhotonPort.read, u, v, softRadiusCenteredBoundary,
      soft_radius_joint_boundary_covariance, K]
    push_cast
    ring
  have hF : Integrable F (μ.prod (ν.prod ν)) := by
    rw [eq]
    exact h₄.sub (h₂.const_mul (K : ℂ))
  have hpoint (s : S) : (∫ z, F (s, z) ∂ν.prod ν) = G s := by
    change (∫ z, W s * ((softRadiusCenteredBoundary hR Z (g s) a b z *
      (softRadiusJointReadout R Z (g s) z (.inl (j, c, x s)) *
        softRadiusJointReadout R Z (g s) z (.inl (k, e, y s))) : ℝ) : ℂ) ∂ν.prod ν) = _
    rw [integral_const_mul, integral_complex_ofReal]
    exact congrArg (fun v : ℝ => W s * (v : ℂ))
      (soft_radius_connected_boundary_pair hR field (g s) a b (j, c, x s) (k, e, y s)).2
  refine ⟨hF, hF.integral_prod_left.congr (.of_forall hpoint), ?_⟩
  rw [integral_prod _ hF]
  exact integral_congr_ae (.of_forall hpoint)

/-- Both physical boundary covariance factors are amputated. In
particular, repeated boundary and interval labels still contribute
both mixed Wick pairings. -/
theorem soft_radius_prepared_amputated_pair {p : TorusMode} (hp : p ≠ 0)
    (probe : Fin 4) (hpj : p probe = 0) (a b : ℂ)
    (j k : Fin 4) (c e : Bool) (x y : S → Torus) (mx : Measurable x) (my : Measurable y)
    (W : S → ℂ) (mW : Measurable W) {C : ℝ} (cap : ∀ s, ‖W s‖ ≤ C) :
    let A : FourierBoundaryPort := (⟨p, hp⟩, probe, a)
    let B : FourierBoundaryPort := (⟨p, hp⟩, probe, b)
    let F := fun t : S × PhotonSample × PhotonSample => W t.1 *
      ((softRadiusCenteredBoundary hR Z (g t.1) A B t.2 *
        (softRadiusJointReadout R Z (g t.1) t.2 (.inl (j, c, x t.1)) *
          softRadiusJointReadout R Z (g t.1) t.2 (.inl (k, e, y t.1))) : ℝ) : ℂ)
    let G := fun s => W s * ((wilsonBoundaryTransfer (g s).1 (softRadiusEnergy R p) ^ 2 *
      (softTransverseIntervalQuadrature (g s) p probe a (j, c, x s) *
          softTransverseIntervalQuadrature (g s) p probe b (k, e, y s) +
        softTransverseIntervalQuadrature (g s) p probe a (k, e, y s) *
          softTransverseIntervalQuadrature (g s) p probe b (j, c, x s)) : ℝ) : ℂ)
    Integrable F (μ.prod (ν.prod ν)) ∧ Integrable G μ ∧
      (softRadiusEnergy R p : ℂ) ^ 2 * (∫ t, F t ∂μ.prod (ν.prod ν)) = ∫ s, G s ∂μ := by
  intro A B F G
  have raw := soft_radius_prepared_connected_pair hR hd g mg depth field hZ
    A B j k c e x y mx my W mW cap
  have point (s : S) : (softRadiusEnergy R p : ℂ) ^ 2 * (∫ z, F (s, z) ∂ν.prod ν) = G s := by
    rw [show (∫ z, F (s, z) ∂ν.prod ν) = W s *
        ((∫ z, softRadiusCenteredBoundary hR Z (g s) A B z *
          (softRadiusJointReadout R Z (g s) z (.inl (j, c, x s)) *
            softRadiusJointReadout R Z (g s) z (.inl (k, e, y s))) ∂ν.prod ν : ℝ) : ℂ) by
      simp only [F, integral_const_mul, integral_complex_ofReal]]
    have he := soft_radius_connected_amputated_pair hR field hp probe hpj a b
      (g s) (j, c, x s) (k, e, y s)
    have hc := congrArg Complex.ofReal he
    push_cast at hc
    change _ = W s * _
    rw [mul_left_comm]
    simpa only [G, A, B, softRadiusCenteredBoundary, Complex.ofReal_mul,
      Complex.ofReal_add, Complex.ofReal_pow] using congrArg (fun t : ℂ => W s * t) hc
  have hG : Integrable G μ :=
    (raw.1.integral_prod_left.const_mul ((softRadiusEnergy R p : ℂ) ^ 2)).congr (.of_forall point)
  refine ⟨raw.1, hG, ?_⟩
  rw [integral_prod _ raw.1, ← integral_const_mul]
  exact integral_congr_ae (.of_forall point)

theorem soft_radius_prepared_amputated_contact {p : TorusMode} (hp : p ≠ 0)
    (probe : Fin 4) (hpj : p probe = 0) (a : ℂ)
    (j : Fin 4) (c : Bool) (x : S → Torus) (mx : Measurable x)
    (W : S → ℂ) (mW : Measurable W) {C : ℝ} (cap : ∀ s, ‖W s‖ ≤ C) :
    let A : FourierBoundaryPort := (⟨p, hp⟩, probe, a)
    (softRadiusEnergy R p : ℂ) ^ 2 *
      (∫ t : S × PhotonSample × PhotonSample, W t.1 *
        ((softRadiusCenteredBoundary hR Z (g t.1) A A t.2 *
          softRadiusJointReadout R Z (g t.1) t.2 (.inl (j, c, x t.1)) ^ 2 : ℝ) : ℂ)
        ∂μ.prod (ν.prod ν)) =
      ∫ s, W s * ((2 * wilsonBoundaryTransfer (g s).1 (softRadiusEnergy R p) ^ 2 *
        softTransverseIntervalQuadrature (g s) p probe a (j, c, x s) ^ 2 : ℝ) : ℂ) ∂μ := by
  intro A
  simpa only [pow_two, two_mul, mul_add, add_mul, mul_assoc] using
    (soft_radius_prepared_amputated_pair hR hd g mg depth field hZ hp probe hpj a a
      j j c c x x mx mx W mW cap).2.2

end Prepared

end UV.WilsonSoft
