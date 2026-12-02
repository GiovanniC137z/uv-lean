import UV.RemainingContactNorm

/-! The literal source endpoint for `eq:OQED-contact-norm-test`. The operator
is constructed from columns of the actual second variations of the finite
reference-subtracted trace log. A positive C2 multiplier on the exterior
radial interval supplies all derivative and measurability data. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace UV

/-- The actual contact operator, reconstructed directly from its trace-log
variation columns in the original Euclidean four-space. -/
def radialLogdetContactOperator (F : ℝ → ℝ) (m e : ℝ) (k : DiracMomentum) :
    DiracMomentum →L[ℝ] DiracMomentum :=
  ∑ j : Fin 4, ContinuousLinearMap.smulRightL ℝ DiracMomentum DiracMomentum
    (EuclideanSpace.proj j)
    (WithLp.toLp 2 (fun i : Fin 4 => radialLogdetContactDifference F m e k i j))

theorem radialLogdetContactOperator_component (F : ℝ → ℝ) (m e : ℝ)
    (k : DiracMomentum) (i j : Fin 4) :
    (radialLogdetContactOperator F m e k (EuclideanSpace.single j 1)) i =
      radialLogdetContactDifference F m e k i j := by
  change (EuclideanSpace.proj i)
    (radialLogdetContactOperator F m e k (EuclideanSpace.single j 1)) = _
  rw [radialLogdetContactOperator, ContinuousLinearMap.sum_apply, map_sum]
  change (∑ d : Fin 4, (EuclideanSpace.single j (1 : ℝ)) d *
    radialLogdetContactDifference F m e k i d) = _
  simp [EuclideanSpace.single_apply]

/-- The radial operator formula is derived from source regularity and the
actual trace-log variations, with no prescribed Hessian or norm premise. -/
theorem radialLogdetContactOperator_eq {F : ℝ → ℝ} {u₀ m : ℝ}
    (hF : ContDiffOn ℝ 2 F (Ioi u₀)) (hpos : ∀ u, u₀ < u → 0 < F u)
    (hm : 0 < m) (e : ℝ) (k : DiracMomentum) (hk : u₀ < ‖k‖ ^ 2) :
    radialLogdetContactOperator F m e k =
      radialContactOperator e (deriv (radialDamperPotential F))
        (deriv (deriv (radialDamperPotential F))) k := by
  obtain ⟨hh, hh₁, _⟩ := radialDamperPotential_derivative_data hF hpos
  have hcolumn (j : Fin 4) :
      (WithLp.toLp 2 (fun i : Fin 4 => radialLogdetContactDifference F m e k i j) :
        DiracMomentum) =
      radialContactOperator e (deriv (radialDamperPotential F))
        (deriv (deriv (radialDamperPotential F))) k (EuclideanSpace.single j 1) := by
    ext i
    exact (radialContactOperator_actual_logdet hm hpos hh hh₁ e k hk i j).symm
  unfold radialLogdetContactOperator
  simp_rw [hcolumn]
  exact (euclideanOperator_column_expansion _).symm

/-- The source's radial/tangential profile, using derivatives of the actual
negative logarithm of the multiplier. -/
def radialLogdetContactNormProfile (F : ℝ → ℝ) (u : ℝ) : ℝ :=
  contactNormProfile (deriv (radialDamperPotential F))
    (deriv (deriv (radialDamperPotential F))) u

theorem radialLogdetContactOperator_norm {F : ℝ → ℝ} {u₀ m : ℝ}
    (hF : ContDiffOn ℝ 2 F (Ioi u₀)) (hpos : ∀ u, u₀ < u → 0 < F u)
    (hm : 0 < m) (e : ℝ) (k : DiracMomentum) (hk : u₀ < ‖k‖ ^ 2) :
    ‖radialLogdetContactOperator F m e k‖ =
      8 * e ^ 2 * radialLogdetContactNormProfile F (‖k‖ ^ 2) := by
  rw [radialLogdetContactOperator_eq hF hpos hm e k hk, radialContactOperator_norm]
  rfl

/-- Exact extended-valued Fourier-normalized norm identity for the actual
trace-log contact. Only the source's exterior C2 and positivity hypotheses are
needed. Zero charge is admitted and infinite integrals retain their values. -/
theorem radialLogdetContactOperator_norm_test {F : ℝ → ℝ} {u₀ m R : ℝ}
    (hF : ContDiffOn ℝ 2 F (Ioi u₀)) (hpos : ∀ u, u₀ < u → 0 < F u)
    (hm : 0 < m) (hR : 0 ≤ R) (hbase : u₀ < R ^ 2) (e : ℝ) :
    ENNReal.ofReal ((2 * Real.pi) ^ (-4 : ℤ)) *
        (∫⁻ k : DiracMomentum in momentumExterior R,
          ENNReal.ofReal ‖radialLogdetContactOperator F m e k‖) =
      ENNReal.ofReal (e ^ 2 / (2 * Real.pi ^ 2)) *
        ∫⁻ u : ℝ in Ioi (R ^ 2),
          ENNReal.ofReal (u * radialLogdetContactNormProfile F u) := by
  obtain ⟨_, hh₁, hh₂⟩ := radialDamperPotential_derivative_data hF hpos
  have h1c : ContinuousOn (deriv (radialDamperPotential F)) (Ioi u₀) :=
    fun u hu => (hh₁ u hu).continuousAt.continuousWithinAt
  have hsub : Ioi (R ^ 2) ⊆ Ioi u₀ := Ioi_subset_Ioi hbase.le
  have heq : (∫⁻ k : DiracMomentum in momentumExterior R,
      ENNReal.ofReal ‖radialLogdetContactOperator F m e k‖) =
      ∫⁻ k : DiracMomentum in momentumExterior R,
        ENNReal.ofReal ‖radialContactOperator e (deriv (radialDamperPotential F))
          (deriv (deriv (radialDamperPotential F))) k‖ := by
    apply setLIntegral_congr_fun (isOpen_lt continuous_const continuous_norm).measurableSet
    intro k hk
    have hsq := hbase.trans ((sq_lt_sq₀ hR (norm_nonneg k)).2 hk)
    dsimp only
    rw [radialLogdetContactOperator_eq hF hpos hm e k hsq]
  rw [heq]
  exact radialContactOperator_norm_test e _ _ hR (h1c.mono hsub) (hh₂.mono hsub)

/-- Exact operator-integrability criterion for the actual source contact.
Nonzero charge is required here, and not in the preceding norm identity. -/
theorem radialLogdetContactOperator_integrable_iff {F : ℝ → ℝ} {u₀ m R e : ℝ}
    (hF : ContDiffOn ℝ 2 F (Ioi u₀)) (hpos : ∀ u, u₀ < u → 0 < F u)
    (hm : 0 < m) (hR : 0 ≤ R) (hbase : u₀ < R ^ 2) (he : e ≠ 0) :
    IntegrableOn (radialLogdetContactOperator F m e) (momentumExterior R) ↔
      (∫⁻ u : ℝ in Ioi (R ^ 2),
        ENNReal.ofReal (u * radialLogdetContactNormProfile F u)) < ∞ := by
  obtain ⟨_, hh₁, hh₂⟩ := radialDamperPotential_derivative_data hF hpos
  have h1c : ContinuousOn (deriv (radialDamperPotential F)) (Ioi u₀) :=
    fun u hu => (hh₁ u hu).continuousAt.continuousWithinAt
  have hsub : Ioi (R ^ 2) ⊆ Ioi u₀ := Ioi_subset_Ioi hbase.le
  have heq : radialLogdetContactOperator F m e =ᵐ[volume.restrict (momentumExterior R)]
      radialContactOperator e (deriv (radialDamperPotential F))
        (deriv (deriv (radialDamperPotential F))) := by
    filter_upwards [ae_restrict_mem (isOpen_lt continuous_const continuous_norm).measurableSet]
      with k hk
    have hsq := hbase.trans ((sq_lt_sq₀ hR (norm_nonneg k)).2 hk)
    exact radialLogdetContactOperator_eq hF hpos hm e k hsq
  exact (integrable_congr heq).trans (radialContactOperator_integrable_iff he hR _ _
    (h1c.mono hsub) (hh₂.mono hsub))

/-- The source's componentwise absolute-integrability test follows for the
actual constant-background trace-log variations, without a norm-equivalence
assumption or a separately supplied derivative profile. -/
theorem radialLogdetContactDifference_integrable_iff {F : ℝ → ℝ} {u₀ m R e : ℝ}
    (hF : ContDiffOn ℝ 2 F (Ioi u₀)) (hpos : ∀ u, u₀ < u → 0 < F u)
    (hm : 0 < m) (hR : 0 ≤ R) (hbase : u₀ < R ^ 2) (he : e ≠ 0) :
    (∀ i j, IntegrableOn (fun k => radialLogdetContactDifference F m e k i j)
      (momentumExterior R)) ↔
      (∫⁻ u : ℝ in Ioi (R ^ 2),
        ENNReal.ofReal (u * radialLogdetContactNormProfile F u)) < ∞ := by
  have hcomponents : IntegrableOn (radialLogdetContactOperator F m e) (momentumExterior R) ↔
      ∀ i j, IntegrableOn (fun k => radialLogdetContactDifference F m e k i j)
        (momentumExterior R) := by
    simp only [IntegrableOn, euclideanOperator_integrable_iff_components,
      radialLogdetContactOperator_component]
  exact hcomponents.symm.trans
    (radialLogdetContactOperator_integrable_iff hF hpos hm hR hbase he)

end UV
