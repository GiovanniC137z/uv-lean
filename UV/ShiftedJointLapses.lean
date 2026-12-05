import UV.ShiftedConditionalHeat
import UV.ExpandedNormalWordIntegralRadialMeasure
import UV.SharedDepthPowerBudget

/-! A finite family of virtual heat lapses with one common depth and fixed,
possibly different, auxiliary masses. Nonnegative moment integrals retain the
value ∞ whenever they diverge. -/

noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal BigOperators

namespace UV.RevisionJointHeat

variable {ι : Type*} [Fintype ι]

/-- Sample a common depth, insert the product of the dimensional conditional
densities, then forget the common depth coordinate. -/
def shiftedJointLaw (w : Measure ℝ) (M : ι → ℝ) : Measure (ι → ℝ) :=
  ((w.prod (Measure.pi fun _ : ι => volume.restrict (Ioi (0:ℝ)))).withDensity
    (fun z => ∏ j, ENNReal.ofReal (shiftedLapseDensity z.1 (M j) (z.2 j)))).map Prod.snd

private theorem measurable_lapse_density (M : ℝ) :
    Measurable (fun z : ℝ × ℝ => shiftedLapseDensity z.1 M z.2) := by
  unfold shiftedLapseDensity; fun_prop

/-- Disintegration for every nonnegative measurable observable, also when
its integral diverges. Only the conditional law at fixed depth factorizes. -/
theorem shifted_joint_disintegration (w : Measure ℝ) [IsFiniteMeasure w]
    (hw : ∀ᵐ r ∂w, 0 < r) (M : ι → ℝ) (f : (ι → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂shiftedJointLaw w M) =
      ∫⁻ r, (∫⁻ x, f x ∂Measure.pi (fun j => oqedHeatMeasure (2*r) (M j))) ∂w := by
  let density := fun (z : ℝ × (ι → ℝ)) => ∏ j, ENNReal.ofReal (shiftedLapseDensity z.1 (M j) (z.2 j))
  have hd : Measurable density := by
    apply Finset.measurable_prod
    intro j _
    exact ((measurable_lapse_density _).comp (measurable_fst.prodMk
      ((measurable_pi_apply j).comp measurable_snd))).ennreal_ofReal
  rw [shiftedJointLaw, lintegral_map hf measurable_snd,
    lintegral_withDensity_eq_lintegral_mul _ (g := fun z => f z.2) hd (hf.comp measurable_snd)]
  simp only [Pi.mul_apply]
  rw [lintegral_prod (fun z => density z * f z.2) (hd.mul (hf.comp measurable_snd)).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hw] with r hr
  have hD (j : ι) : Measurable (shiftedLapseDensity r (M j)) :=
    (measurable_lapse_density (M j)).comp (measurable_const.prodMk measurable_id)
  simp_rw [shifted_lapse_law hr]
  rw [UV.ExpandedNormalWord.pi_withDensity_real _ _ hD,
    lintegral_withDensity_eq_lintegral_mul _ (f := fun x : ι → ℝ => ∏ j, ENNReal.ofReal (shiftedLapseDensity r (M j) (x j))) (Finset.measurable_prod _ fun j _ =>
      ((hD j).comp (measurable_pi_apply j)).ennreal_ofReal) hf]
  rfl

theorem shifted_joint_probability (w : Measure ℝ) [IsProbabilityMeasure w]
    (hw : ∀ᵐ r ∂w, 0 < r) (M : ι → ℝ) (hM : ∀ j, 0 ≤ M j) :
    IsProbabilityMeasure (shiftedJointLaw w M) := by
  constructor
  have h := shifted_joint_disintegration w hw M (fun _ => 1) measurable_const
  simpa using h.trans (show
    (∫⁻ r, (∫⁻ _ : ι → ℝ, (1:ℝ≥0∞) ∂Measure.pi (fun j => oqedHeatMeasure (2*r) (M j))) ∂w) =
      ∫⁻ _ : ℝ, (1:ℝ≥0∞) ∂w from by
        apply lintegral_congr_ae
        filter_upwards [hw] with r hr
        letI (j : ι) := oqedHeatMeasure_probability (show 0 ≤ 2*r by positivity) (hM j)
        simp)

theorem shifted_joint_massless (w : Measure ℝ) [IsFiniteMeasure w] (hw : ∀ᵐ r ∂w, 0 < r) :
    shiftedJointLaw w (fun _ : ι => 0) = sharedDepthHeatLaw w := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [shifted_joint_disintegration w hw _ _ hf, sharedDepthHeatLaw_lintegral w _ hf]

/-- Exact extended integral over the same depth, with no independence
assumption on unconditioned edges. -/
theorem shifted_joint_inverse (w : Measure ℝ) [IsFiniteMeasure w] (hw : ∀ᵐ r ∂w, 0 < r)
    (M u : ι → ℝ) :
    (∫⁻ x, ∏ j, ENNReal.ofReal ((x : ι → ℝ) j ^ (-u j)) ∂shiftedJointLaw w M) =
      ∫⁻ r, ∏ j, inverseMoment (oqedHeatMeasure (2*r) (M j)) (u j) ∂w := by
  have hm (j : ι) : Measurable (fun t : ℝ => ENNReal.ofReal (t^(-u j))) := by fun_prop
  rw [shifted_joint_disintegration w hw M (fun x => ∏ j, ENNReal.ofReal (x j ^ (-u j))) (Finset.measurable_prod _ fun j _ =>
    (hm j).comp (measurable_pi_apply j))]
  apply lintegral_congr_ae
  filter_upwards [hw] with r hr
  rw [network_lintegral_fintype_prod _ _ hm]
  apply Finset.prod_congr rfl
  intro j _
  have hpos : ∀ᵐ t ∂oqedHeatMeasure (2*r) (M j), t ∈ Ioi (0:ℝ) := by
    rw [ae_iff]
    simpa only [mem_Ioi, not_lt] using
      oqedHeatMeasure_nonnegative_support (show 0 < 2*r by positivity) (M j)
  rw [inverseMoment, Measure.restrict_eq_self_of_ae_mem hpos]

/-- A fixed finite product costs at most one inverse depth power at zero
and remains uniformly bounded over depths greater than one. -/
private theorem conditional_product_upper (M u : ι → ℝ) (hM : ∀ j, 0 ≤ M j) (hu : ∀ j, 0 < u j) :
    ∃ K : ℝ, 0 < K ∧ ∀ {r : ℝ}, 0 < r →
      (∏ j, inverseMoment (oqedHeatMeasure (2*r) (M j)) (u j)) ≤
        ENNReal.ofReal (K * (1 + r^(-2*∑ j,u j))) := by
  classical
  choose C hC hc using fun j => shifted_lapse_bound (hu j)
  let D := fun j => C j * (1 + (M j)^(u j))
  have hD (j) : 0 < D j := mul_pos (hC j) (by linarith [rpow_nonneg (hM j) (u j)])
  refine ⟨∏ j, D j, Finset.prod_pos (fun j _ => hD j), fun {r} hr => ?_⟩
  let p := fun j => if r ≤ 1 then r^(-2*u j) else 1
  have hp (j) : 0 ≤ p j := by dsimp [p]; split_ifs <;> positivity
  have hone (j) : inverseMoment (oqedHeatMeasure (2*r) (M j)) (u j) ≤ ENNReal.ofReal (D j * p j) := by
    refine (hc j hr (hM j)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [div_eq_mul_inv, mul_rpow (hM j) (inv_nonneg.mpr hr.le), inv_rpow hr.le, ← rpow_neg hr.le]
    unfold D
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (hC j).le
    by_cases hr1 : r ≤ 1
    · have hh := rpow_le_rpow_of_exponent_ge hr hr1 (by linarith [hu j] : -2*u j ≤ -u j)
      dsimp [p]; rw [if_pos hr1]
      nlinarith [mul_le_mul_of_nonneg_left hh (rpow_nonneg (hM j) (u j))]
    · have h1r := le_of_not_ge hr1
      have hh := rpow_le_one_of_one_le_of_nonpos h1r (neg_nonpos.mpr (hu j).le)
      have h2 := rpow_le_one_of_one_le_of_nonpos h1r (show -2*u j ≤ 0 by linarith [hu j])
      dsimp [p]; rw [if_neg hr1]
      nlinarith [mul_le_mul_of_nonneg_left hh (rpow_nonneg (hM j) (u j))]
  refine (Finset.prod_le_prod' (fun j _ => hone j)).trans ?_
  rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ => mul_nonneg (hD j).le (hp j)), Finset.prod_mul_distrib]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun j _ => (hD j).le)
  by_cases h : r ≤ 1
  · simp only [p, if_pos h, ← rpow_sum_of_pos hr, ← Finset.mul_sum, le_add_iff_nonneg_left, zero_le_one]
  · simp only [p, if_neg h, Finset.prod_const_one, le_add_iff_nonneg_right, rpow_nonneg hr.le]

/-- For a finite law supported at positive depth, the mixed inverse-lapse
moment exists exactly when the depth has the indicated inverse moment. This
characterizes the moment budget used in an absolute graph estimate. -/
theorem shifted_joint_finite_iff (w : Measure ℝ) [IsFiniteMeasure w] (hw : ∀ᵐ r ∂w, 0 < r)
    (M u : ι → ℝ) (hM : ∀ j, 0 ≤ M j) (hu : ∀ j, 0 < u j) :
    (∫⁻ x, ∏ j, ENNReal.ofReal ((x : ι → ℝ) j^(-u j)) ∂shiftedJointLaw w M) < ⊤ ↔
      inverseMoment w (2*∑ j,u j) < ⊤ := by
  rw [shifted_joint_inverse w hw]
  have hres : w.restrict (Ioi 0) = w := Measure.restrict_eq_self_of_ae_mem hw
  conv_rhs => rw [inverseMoment, hres]
  let K := ∏ j, Gamma (u j+1/2)/sqrt π
  have hK : 0 < K := Finset.prod_pos fun j _ => div_pos (Gamma_pos_of_pos (by linarith [hu j])) (sqrt_pos.mpr pi_pos)
  constructor
  · intro h
    have hl : (∫⁻ r, ENNReal.ofReal K * ENNReal.ofReal (r^(-(2*∑ j,u j))) ∂w) < ⊤ := by
      refine lt_of_le_of_lt (lintegral_mono_ae ?_) h
      filter_upwards [hw] with r hr
      calc
        _ = ∏ j, inverseMoment (oqedHeatMeasure (2*r) 0) (u j) := by
          have hm (j : ι) := sharedDepth_inverseMoment hr (show -(1/2:ℝ) < u j by linarith [hu j])
          simp_rw [hm]
          rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ => mul_nonneg
            (div_nonneg (Gamma_pos_of_pos (by linarith [hu j])).le (sqrt_nonneg _)) (rpow_nonneg hr.le _)),
            Finset.prod_mul_distrib, ← rpow_sum_of_pos hr, ← Finset.mul_sum, ← ENNReal.ofReal_mul hK.le]
          congr 3
          ring
        _ ≤ _ := Finset.prod_le_prod' (fun j _ => inverse_lapse_mono_mass hr (hu j) le_rfl (hM j))
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hl
    by_contra! hinf
    rw [top_le_iff.mp hinf, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hK)] at hl
    exact hl.false
  · intro h
    obtain ⟨C,hC,bound⟩ := conditional_product_upper M u hM hu
    refine lt_of_le_of_lt (lintegral_mono_ae (hw.mono fun r hr => bound hr)) ?_
    calc
      _ = ENNReal.ofReal C * (w univ + ∫⁻ r, ENNReal.ofReal (r^(-(2*∑ j,u j))) ∂w) := by
        simp_rw [ENNReal.ofReal_mul hC.le]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        calc
          _ = ∫⁻ r, (1 + ENNReal.ofReal (r^(-(2*∑ j,u j)))) ∂w := by
            apply lintegral_congr_ae
            filter_upwards [hw] with r hr
            rw [ENNReal.ofReal_add zero_le_one (rpow_nonneg hr.le _), ENNReal.ofReal_one, neg_mul]
          _ = _ := by rw [lintegral_add_left measurable_const]; simp
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _, h⟩)

/-- In the manuscript's cubic two-edge example, disintegration over the
common depth produces a measure different from the product of its marginals. -/
theorem cubic_joint_ne_product {R : ℝ} (hR : 0 < R) :
    let ρ : Measure (Fin 2 → ℝ) := sharedDepthHeatLaw (SharedDepthPowerBudget.law 3 R)
    ρ ≠ Measure.pi (fun j : Fin 2 => ρ.map (fun x => x j)) := by
  intro ρ heq
  letI := SharedDepthPowerBudget.law_probability (by norm_num : (0:ℝ) < 3) hR
  let f := fun t : ℝ => ENNReal.ofReal (t^(-(1:ℝ)))
  have hf : Measurable f := by unfold f; fun_prop
  let μ := fun j : Fin 2 => ρ.map (fun x => x j)
  have hm (j : Fin 2) : (∫⁻ t, f t ∂μ j) = ENNReal.ofReal (3/(2*R^2)) := by
    rw [show μ j = ρ.map (fun x => x j) from rfl, lintegral_map hf (measurable_pi_apply j)]
    exact (SharedDepthPowerBudget.two_loop_counterexample hR).1 j
  have hs := sharedDepthHeatLaw_ae_pos (ι:=Fin 2) (SharedDepthPowerBudget.law 3 R)
    ((SharedDepthPowerBudget.ae_depth_interval 3 R).mono fun _ hr => hr.1)
  have htop : (∫⁻ x, ∏ j, f (x j) ∂ρ) = ⊤ := by
    refine Eq.trans (lintegral_congr_ae (μ:=ρ) ?_) (SharedDepthPowerBudget.two_loop_counterexample hR).2
    filter_upwards [hs] with x hx
    rw [Fin.prod_univ_two, ENNReal.ofReal_mul (rpow_nonneg (hx 0).le _)]
  have hprod : (∫⁻ x, ∏ j, f (x j) ∂ρ) = ∏ j, (∫⁻ t, f t ∂μ j) :=
    (congrArg (fun η : Measure (Fin 2 → ℝ) => ∫⁻ x, ∏ j, f (x j) ∂η) heq).trans
      (network_lintegral_fintype_prod μ (fun _ => f) (fun _ => hf))
  rw [htop, Fin.prod_univ_two, hm, hm] at hprod
  exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne hprod.symm


end UV.RevisionJointHeat
