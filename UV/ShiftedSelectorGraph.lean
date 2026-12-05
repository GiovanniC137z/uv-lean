import UV.ShiftedJointLapses

/-! Consequences of using the same selector in every edge of a graph.
The external kinetic variables are nonnegative Euclidean variables on the
fixed copy. Each edge may have its own fixed auxiliary mass. -/

noncomputable section
open MeasureTheory Set Real Filter Asymptotics
open scoped ENNReal BigOperators Topology

namespace UV.RevisionJointHeat
variable {ι : Type*} [Fintype ι]

private theorem selector_positive_depth (A B v : ℝ) : ∀ᵐ r ∂selectorLaw A B v, 0 < r :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

/-- Every finite collection of shifted inverse moments is integrable for the
positive selector, with unrestricted fixed nonnegative masses. -/
theorem shifted_selector_moments {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (v : ℝ)
    (M u : ι → ℝ) (hM : ∀ j, 0 ≤ M j) (hu : ∀ j, 0 < u j) :
    (∫⁻ x, ∏ j, ENNReal.ofReal ((x : ι → ℝ) j^(-u j)) ∂shiftedJointLaw (selectorLaw A B v) M) < ⊤ := by
  letI := selectorLaw_probability hA hB v
  have hw := selector_positive_depth A B v
  rw [shifted_joint_finite_iff _ hw _ _ hM hu, inverseMoment, Measure.restrict_eq_self_of_ae_mem (s:=Ioi 0) hw,
    lt_top_iff_ne_top, lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (hw.mono fun r hr => rpow_nonneg hr.le _)]
  exact (selectorLaw_moment_Z hA hB v _).1

private theorem gamma_selector_probability {A v : ℝ} (hA : 0 < A) (hv : 0 < v) :
    IsProbabilityMeasure (selectorLaw A 0 v) := by
  have hZ : 0 < selectorZ A 0 v := by
    rw [selectorZ_zero_gamma hA hv]
    exact mul_pos (rpow_pos_of_pos hA _) (Gamma_pos_of_pos hv)
  constructor
  rw [← lintegral_one]
  have hp := selectorLaw_lintegral A 0 v (fun _ => 1) measurable_const hZ
  simp only [ENNReal.ofReal_one, one_mul] at hp
  rw [hp, ← ofReal_integral_eq_lintegral_ofReal ((selectorDensity_zero_integrable_iff hA).mpr hv)
    ((ae_restrict_mem measurableSet_Ioi).mono fun r hr => by
      exact mul_nonneg (rpow_nonneg hr.le _) (exp_nonneg _)),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le)]
  change ENNReal.ofReal ((selectorZ A 0 v)⁻¹ * selectorZ A 0 v) = 1
  simp [hZ.ne']

/-- Without the inverse-depth penalty the exact threshold includes divergence
at equality, even with shifted transfers on the edges. -/
theorem gamma_selector_joint_threshold {A v : ℝ} (hA : 0 < A) (hv : 0 < v)
    (M u : ι → ℝ) (hM : ∀ j, 0 ≤ M j) (hu : ∀ j, 0 < u j) :
    (∫⁻ x, ∏ j, ENNReal.ofReal ((x : ι → ℝ) j^(-u j)) ∂shiftedJointLaw (selectorLaw A 0 v) M) < ⊤ ↔
      2 * ∑ j,u j < v := by
  letI := gamma_selector_probability hA hv
  have hw := selector_positive_depth A 0 v
  rw [shifted_joint_finite_iff _ hw _ _ hM hu, inverseMoment, Measure.restrict_eq_self_of_ae_mem (s:=Ioi 0) hw,
    lt_top_iff_ne_top, lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (hw.mono fun r hr => rpow_nonneg hr.le _), selectorLaw_zero_inverseMoment_iff hA hv]

/-- The joint Laplace multiplier for independent conditional lapses is the
single depth transform evaluated at the sum of the edge profiles. -/
theorem shifted_joint_laplace (w : Measure ℝ) [IsFiniteMeasure w] (hw : ∀ᵐ r ∂w, 0 < r)
    (M x : ι → ℝ) (hx : ∀ j, 0 ≤ x j) :
    (∫⁻ t, ∏ j, ENNReal.ofReal (exp (-(t : ι → ℝ) j * x j)) ∂shiftedJointLaw w M) =
      ∫⁻ r, ENNReal.ofReal (exp (-(2*∑ j, depthProfile (M j) (x j))*r)) ∂w := by
  have hm (j : ι) : Measurable (fun t : ℝ => ENNReal.ofReal (exp (-t*x j))) := by fun_prop
  rw [shifted_joint_disintegration w hw M (fun t => ∏ j, ENNReal.ofReal (exp (-t j * x j)))
    (Finset.measurable_prod _ fun j _ => (hm j).comp (measurable_pi_apply j))]
  apply lintegral_congr_ae
  filter_upwards [hw] with r hr
  have ha : 0 < 2*r := by positivity
  rw [network_lintegral_fintype_prod _ _ hm]
  have hk (j : ι) :
      (∫⁻ t, ENNReal.ofReal (exp (-t*x j)) ∂oqedHeatMeasure (2*r) (M j)) =
        ENNReal.ofReal (kernel (2*r) (M j) (x j)) := by
    have hneg := measure_mono_null Iio_subset_Iic_self (oqedHeatMeasure_nonnegative_support ha (M j))
    have hzero := oqedHeatMeasure_no_atom_zero ha (M j)
    have hpos := ae_positive_of_support_no_atom _ hneg hzero
    have hh := positiveLaplace_eq_ofReal_laplace _ hneg hzero (hx j)
    rwa [positiveLaplace, Measure.restrict_eq_self_of_ae_mem (s:=Ioi 0) hpos, oqedHeatMeasure_laplace ha.le (hx j)] at hh
  simp_rw [hk, kernel]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ => exp_nonneg _), ← Real.exp_sum, ← Finset.mul_sum]
  ring_nf

theorem shifted_selector_transform {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (v : ℝ)
    (M x : ι → ℝ) (hM : ∀ j, 0 ≤ M j) (hx : ∀ j, 0 ≤ x j) :
    (∫⁻ t, ∏ j, ENNReal.ofReal (exp (-(t : ι → ℝ) j * x j))
      ∂shiftedJointLaw (selectorLaw A B v) M).toReal =
        selectorTransform A B v (2*∑ j, depthProfile (M j) (x j)) := by
  letI := selectorLaw_probability hA hB v
  have hw := selector_positive_depth A B v
  rw [shifted_joint_laplace _ hw _ _ hx, selectorTransform]
  have hp : 0 ≤ 2*∑ j, depthProfile (M j) (x j) :=
    mul_nonneg two_pos.le (Finset.sum_nonneg fun j _ => depthProfile_nonneg (hM j) (hx j))
  have hi : Integrable (fun r : ℝ => exp (-(2*∑ j, depthProfile (M j) (x j))*r)) (selectorLaw A B v) := by
    apply (integrable_const (1:ℝ)).mono' (by fun_prop)
    filter_upwards [hw] with r hr
    rw [Real.norm_of_nonneg (exp_nonneg _)]
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp) hr.le)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => exp_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => exp_nonneg _)]

/-- The large-frequency equivalent along any family for which the sum of
profiles tends to infinity. Dependence on the edge momenta is unrestricted. -/
theorem shifted_selector_transform_tail {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (v : ℝ)
    (M : ι → ℝ) (x : ℝ → ι → ℝ) (hM : ∀ j, 0 ≤ M j) (hx : ∀ p j, 0 ≤ x p j)
    (hω : Tendsto (fun p => 2*∑ j, depthProfile (M j) (x p j)) atTop atTop) :
    let ω := fun p => 2*∑ j, depthProfile (M j) (x p j)
    (fun p => (∫⁻ t, ∏ j, ENNReal.ofReal (exp (-(t : ι → ℝ) j * x p j))
      ∂shiftedJointLaw (selectorLaw A B v) M).toReal) ~[atTop]
      (fun p => selectorTailConstant A B v * (A+ω p)^(-v/2-1/4) * exp (-2*sqrt (B*(A+ω p)))) := by
  dsimp only
  simp_rw [shifted_selector_transform hA hB v M _ hM (hx _)]
  exact (selectorTransform_asymptotic hA hB v).comp_tendsto hω

end UV.RevisionJointHeat
