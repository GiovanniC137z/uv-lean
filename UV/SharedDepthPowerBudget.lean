import UV.RevisionJointHeatMoments
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Sharp joint Gaussian graph budgets for the normalized power law on a
finite interval of positive shared depths. All moments which can diverge
are kept as nonnegative extended integrals. -/
noncomputable section

namespace UV.SharedDepthPowerBudget

open MeasureTheory Real Set UV.RevisionJointHeat
open scoped ENNReal BigOperators

/-- Source density θ r^(θ−1)/R^θ on (0,R]. The single endpoint R has no atom. -/
def law (θ R : ℝ) : Measure ℝ :=
  (volume.restrict (Ioc 0 R)).withDensity (fun r => ENNReal.ofReal (θ/R^θ * r^(θ-1)))

theorem ae_depth_interval (θ R : ℝ) : ∀ᵐ r ∂law θ R, r ∈ Ioc 0 R :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)

private theorem depth_reduction {θ R : ℝ} (hθ : 0 < θ) (hR : 0 < R) (u : ℝ) :
    (∫⁻ r, ENNReal.ofReal (r^(-u)) ∂law θ R) =
      ENNReal.ofReal (θ/R^θ) * ∫⁻ r in Ioc 0 R, ENNReal.ofReal (r^(θ-1-u)) := by
  unfold law
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
    ← lintegral_const_mul _ (by fun_prop)]
  apply setLIntegral_congr_fun measurableSet_Ioc
  intro r hr
  simp only [Pi.mul_apply]
  have hC := div_pos hθ (rpow_pos_of_pos hR θ)
  rw [← ENNReal.ofReal_mul (mul_nonneg hC.le (rpow_nonneg hr.1.le _)),
    ← ENNReal.ofReal_mul hC.le, mul_assoc, ← rpow_add hr.1, sub_eq_add_neg (θ-1) u]

private theorem positive_factor {c : ℝ} (hc : 0 < c) (X : ℝ≥0∞) :
    ENNReal.ofReal c * X < ⊤ ↔ X < ⊤ := by
  by_cases hX : X = ⊤
  · simp [hX, ENNReal.ofReal_ne_zero_iff.mpr hc]
  · exact iff_of_true (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hX))
      (lt_top_iff_ne_top.mpr hX)

private theorem volume_power_integrability {q R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun r : ℝ => r ^ q) (Ioc 0 R) ↔ -1 < q := by
  rw [integrableOn_Ioc_iff_integrableOn_Ioo, intervalIntegral.integrableOn_Ioo_rpow_iff hR]

private theorem volume_power_finite {q R : ℝ} (hR : 0 < R) :
    (∫⁻ r in Ioc 0 R, ENNReal.ofReal (r^q)) < ⊤ ↔ -1 < q := by
  have hm : Measurable (fun r : ℝ => r ^ q) := by fun_prop
  have hn : ∀ᵐ r ∂volume.restrict (Ioc 0 R), 0 ≤ r ^ q :=
    (ae_restrict_mem measurableSet_Ioc).mono fun r hr => rpow_nonneg hr.1.le q
  have h : (∫⁻ r in Ioc 0 R, ENNReal.ofReal (r^q)) ≠ ⊤ ↔
      IntegrableOn (fun r : ℝ => r^q) (Ioc 0 R) :=
    lintegral_ofReal_ne_top_iff_integrable (f := fun r : ℝ => r^q)
      (μ := volume.restrict (Ioc 0 R)) hm.aestronglyMeasurable hn
  exact lt_top_iff_ne_top.trans (h.trans (volume_power_integrability hR))

theorem depth_moment_finite_iff {θ R : ℝ} (hθ : 0 < θ) (hR : 0 < R) (u : ℝ) :
    (∫⁻ r, ENNReal.ofReal (r^(-u)) ∂law θ R) < ⊤ ↔ u < θ := by
  rw [depth_reduction hθ hR, positive_factor (div_pos hθ (rpow_pos_of_pos hR θ)),
    volume_power_finite hR]
  constructor <;> intro h <;> linarith

theorem depth_moment_value {θ R u : ℝ} (hθ : 0 < θ) (hR : 0 < R) (hu : u < θ) :
    (∫⁻ r, ENNReal.ofReal (r^(-u)) ∂law θ R) =
      ENNReal.ofReal (θ * R^(-u) / (θ-u)) := by
  have hq : -1 < θ - 1 - u := by linarith
  have hI : IntegrableOn (fun r : ℝ => r^(θ-1-u)) (Ioc 0 R) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo, intervalIntegral.integrableOn_Ioo_rpow_iff hR]
    exact hq
  have hC := div_pos hθ (rpow_pos_of_pos hR θ)
  rw [depth_reduction hθ hR, ←ofReal_integral_eq_lintegral_ofReal hI
    ((ae_restrict_mem measurableSet_Ioc).mono fun r hr => rpow_nonneg hr.1.le _),
    ←intervalIntegral.integral_of_le hR.le, integral_rpow (Or.inl hq),
    show θ-1-u+1 = θ-u by ring, zero_rpow (sub_pos.mpr hu).ne',sub_zero,
    ←ENNReal.ofReal_mul hC.le, rpow_sub hR, rpow_neg hR.le]
  congr 1
  field_simp

theorem law_probability {θ R : ℝ} (hθ : 0 < θ) (hR : 0 < R) :
    IsProbabilityMeasure (law θ R) := by
  constructor
  have h := depth_moment_value (u := 0) hθ hR hθ
  simpa [hθ.ne'] using h

/-- Project the full graph to any finite selected edge set *after* mixing over
one depth. The selected marginal retains precisely the same mixing measure. -/
theorem selected_lintegral {ι : Type*} [Fintype ι] (w : Measure ℝ) [IsFiniteMeasure w]
    (hw : ∀ᵐ r ∂w, 0 < r) (S : Finset ι) (f : (S → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ell : ι → ℝ, f (fun j : S => ell j) ∂sharedDepthHeatLaw w) =
      ∫⁻ ell : S → ℝ, f ell ∂sharedDepthHeatLaw w := by
  classical
  have hm : Measurable (fun ell : ι → ℝ => fun j : S => ell j) :=
    measurable_pi_lambda _ (fun j => measurable_pi_apply j.val)
  rw [sharedDepthHeatLaw_lintegral w (fun ell : ι → ℝ => f (fun j : S => ell j)) (hf.comp hm),
    sharedDepthHeatLaw_lintegral w f hf]
  apply lintegral_congr_ae
  filter_upwards [hw] with r hr
  let μ := oqedHeatMeasure (2*r) 0
  letI : IsProbabilityMeasure μ := oqedHeatMeasure_probability (mul_pos two_pos hr).le (le_refl 0)
  have he := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => μ) (fun j => j ∈ S)
  have hp : MeasurePreserving (@Prod.fst (S → ℝ) ({j : ι // j ∉ S} → ℝ))
      ((Measure.pi fun _ : S => μ).prod (Measure.pi fun _ : {j : ι // j ∉ S} => μ))
      (Measure.pi fun _ : S => μ) := measurePreserving_fst
  have hh := he.lintegral_comp (f := fun z : (S → ℝ) × ({j : ι // j ∉ S} → ℝ) => f z.1)
    (hf.comp measurable_fst)
  have hinst : Subtype.fintype (fun j : ι => j ∈ S) = Finset.Subtype.fintype S := Subsingleton.elim _ _
  rw [hinst] at hh
  exact hh.trans (hp.lintegral_comp hf)

/-- The graph-law marginal on the selected slots, as an equality of measures. -/
theorem selected_measurePreserving {ι : Type*} [Fintype ι] (w : Measure ℝ) [IsFiniteMeasure w]
    (hw : ∀ᵐ r ∂w, 0 < r) (S : Finset ι) :
    MeasurePreserving (fun ell : ι → ℝ => fun j : S => ell j)
      (sharedDepthHeatLaw w) (sharedDepthHeatLaw w) := by
  have hm : Measurable (fun ell : ι → ℝ => fun j : S => ell j) :=
    measurable_pi_lambda _ (fun j => measurable_pi_apply j.val)
  refine ⟨hm, Measure.ext_of_lintegral _ (fun f hf => ?_)⟩
  rw [lintegral_map hf hm]
  exact selected_lintegral w hw S f hf

/-- The source's exact worst-degree exponent R_G suffices for the selected
Gaussian budget on the full graph law, for any positive reference depth. -/
theorem selected_depth_budget {ι A : Type*} [Fintype ι] [Fintype A] [Nonempty A]
    (w : Measure ℝ) [IsProbabilityMeasure w] (hw : ∀ᵐ r ∂w, 0 < r) (S : Finset ι)
    (c : A → ℝ) (d : A → S → ℝ) (hd : ∀ a j, 0 ≤ d a j) {rref : ℝ} (href : 0 < rref)
    (hcut : IntegrableOn (fun r : ℝ => r ^ (-(2 * (Fintype.card S : ℝ) +
      Finset.univ.sup' Finset.univ_nonempty (fun a => ∑ j, d a j)))) (Ioc 0 rref) w) :
    Integrable (jointBudget (fun (j : S) (ell : ι → ℝ) => ell j) d (fun a _ => c a))
      (sharedDepthHeatLaw w) := by
  let D := Finset.univ.sup' Finset.univ_nonempty (fun a => ∑ j, d a j)
  have hsum (a : A) : ∑ j, d a j ≤ D := Finset.le_sup' (fun a => ∑ j, d a j) (Finset.mem_univ a)
  let a₀ : A := Classical.choice inferInstance
  have hD : 0 ≤ D := (Finset.sum_nonneg (fun j _ => hd a₀ j)).trans (hsum a₀)
  exact (selected_measurePreserving w hw S).integrable_comp_of_integrable
    (sharedDepth_jointBudget_integrable w hw c d hd hD hsum href hcut)

/-- Exact joint inverse-lapse display for a selected subset of a possibly
larger finite graph, including divergent extended moments. -/
theorem selected_joint_inverse_lapse {ι : Type*} [Fintype ι] (w : Measure ℝ) [IsFiniteMeasure w]
    (hw : ∀ᵐ r ∂w, 0 < r) (S : Finset ι) (u : S → ℝ) (hu : ∀ j, 0 < u j) :
    (∫⁻ ell : ι → ℝ, ENNReal.ofReal (∏ j : S, (ell j)^(-u j)) ∂sharedDepthHeatLaw w) =
      ENNReal.ofReal (∏ j : S, Gamma (u j+1/2)/sqrt π) *
        ∫⁻ r, ENNReal.ofReal (r^(-2*∑ j : S,u j)) ∂w := by
  have hm : Measurable (fun ell : S → ℝ => ENNReal.ofReal (∏ j, (ell j)^(-u j))) := by
    apply Measurable.ennreal_ofReal
    apply Finset.measurable_prod
    intro j _
    have := measurable_pi_apply (X := fun _ : S => ℝ) j
    fun_prop
  exact (selected_lintegral w hw S _ hm).trans (sharedDepth_joint_inverseMoment w hw u hu)

/-- Sharp finiteness and the exact finite value of the shared inverse-lapse
moment for an arbitrary finite selected family. -/
theorem joint_moment {ι : Type*} [Fintype ι] {θ R : ℝ} (hθ : 0 < θ) (hR : 0 < R)
    (u : ι → ℝ) (hu : ∀ j, 0 < u j) :
    let I := ∫⁻ ell, ENNReal.ofReal (∏ j, (ell : ι → ℝ) j ^ (-u j))
      ∂sharedDepthHeatLaw (law θ R)
    (I < ⊤ ↔ 2 * ∑ j, u j < θ) ∧ (2 * ∑ j, u j < θ →
      I = ENNReal.ofReal ((∏ j, Gamma (u j + 1/2) / sqrt π) *
        (θ * R ^ (-(2 * ∑ j, u j)) / (θ - 2 * ∑ j, u j)))) := by
  letI := law_probability hθ hR
  have hK : 0 < ∏ j, Gamma (u j + 1/2) / sqrt π :=
    Finset.prod_pos fun j _ => div_pos (Gamma_pos_of_pos (by linarith [hu j])) (sqrt_pos.mpr pi_pos)
  dsimp only
  rw [sharedDepth_joint_inverseMoment (law θ R) ((ae_depth_interval θ R).mono fun _ hr => hr.1) u hu]
  simp only [neg_mul]
  constructor
  · rw [←depth_moment_finite_iff hθ hR (2*∑ j,u j)]
    exact positive_factor hK _
  · intro hsum
    rw [depth_moment_value hθ hR hsum, ENNReal.ofReal_mul hK.le]

/-- A marginal in the *same joint law* as the graph. Integrating out the
other conditional lapse slots leaves the one-edge Gamma factor. -/
theorem marginal_moment {ι : Type*} [Fintype ι] {θ R : ℝ} (hθ : 0 < θ) (hR : 0 < R)
    (j : ι) (u : ℝ) (hu : 0 < u) :
    (∫⁻ ell : ι → ℝ, ENNReal.ofReal ((ell j)^(-u)) ∂sharedDepthHeatLaw (law θ R)) =
      ENNReal.ofReal (Gamma (u+1/2)/sqrt π) *
        ∫⁻ r, ENNReal.ofReal (r^(-(2*u))) ∂law θ R := by
  letI := law_probability hθ hR
  have hm : Measurable (fun ell : ι → ℝ => ENNReal.ofReal ((ell j)^(-u))) := by
    have := measurable_pi_apply (X := fun _ : ι => ℝ) j
    fun_prop
  rw [sharedDepthHeatLaw_lintegral _ _ hm, ←lintegral_const_mul _ (by fun_prop)]
  apply lintegral_congr_ae
  filter_upwards [ae_depth_interval θ R] with r hr
  have h2r := mul_pos two_pos hr.1
  letI := oqedHeatMeasure_probability h2r.le (le_refl 0)
  have hp := measurePreserving_eval (fun _ : ι => oqedHeatMeasure (2*r) 0) j
  have hmap := hp.lintegral_comp (f := fun x : ℝ => ENNReal.ofReal (x^(-u))) (by fun_prop)
  have hpos : ∀ᵐ x ∂oqedHeatMeasure (2*r) 0, 0 < x := by
    rw [ae_iff]
    convert oqedHeatMeasure_nonnegative_support h2r 0 using 2
    ext x
    simp
  have hrest : (oqedHeatMeasure (2*r) 0).restrict (Ioi 0) = _ := Measure.restrict_eq_self_of_ae_mem hpos
  have hi := sharedDepth_inverseMoment (u := u) hr.1 (by linarith)
  rw [inverseMoment, hrest] at hi
  have hK := div_pos (Gamma_pos_of_pos (show 0 < u+1/2 by linarith)) (sqrt_pos.mpr pi_pos)
  exact hmap.trans (by simpa only [ENNReal.ofReal_mul hK.le, neg_mul] using hi)

/-- At θ = 3 this is precisely the open-interval density in the manuscript. -/
theorem cubic_law_density (R : ℝ) :
    law 3 R = (volume.restrict (Ioo 0 R)).withDensity
      (fun r : ℝ => ENNReal.ofReal (3*r^2/R^3)) := by
  unfold law
  rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume) (a := 0) (b := R))]
  apply withDensity_congr_ae
  filter_upwards with r
  congr 1
  rw [show (3:ℝ)-1 = 2 by norm_num, rpow_two, show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, rpow_natCast]
  ring

theorem cubic_depth_second_moment {R : ℝ} (hR : 0 < R) :
    (∫⁻ r, ENNReal.ofReal (r^(-(2:ℝ))) ∂law 3 R) = ENNReal.ofReal (3/R^2) := by
  rw [depth_moment_value (by norm_num) hR (by norm_num), rpow_neg hR.le, rpow_two]
  norm_num [div_eq_mul_inv]

/-- The source's two-loop comparison: every marginal first inverse lapse is
finite, with its exact normalization, while their common-depth product diverges. -/
theorem two_loop_counterexample {R : ℝ} (hR : 0 < R) :
    (∀ j : Fin 2, (∫⁻ ell : Fin 2 → ℝ, ENNReal.ofReal ((ell j)^(-(1:ℝ)))
      ∂sharedDepthHeatLaw (law 3 R)) = ENNReal.ofReal (3/(2*R^2))) ∧
    (∫⁻ ell : Fin 2 → ℝ, ENNReal.ofReal ((ell 0)^(-(1:ℝ)) * (ell 1)^(-(1:ℝ)))
      ∂sharedDepthHeatLaw (law 3 R)) = ⊤ := by
  constructor
  · intro j
    rw [marginal_moment (by norm_num) hR j 1 (by norm_num),
      depth_moment_value (by norm_num) hR (by norm_num)]
    have hG : Gamma (1+1/2) = (1/2)*sqrt π := by
      rw [add_comm, Gamma_add_one (by norm_num : (1/2:ℝ) ≠ 0), Gamma_one_half_eq]
    rw [hG, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_one, rpow_neg hR.le, rpow_two]
    field_simp [hR.ne', (sqrt_pos.mpr pi_pos).ne']
    ring
  · have h := (joint_moment (θ := 3) (by norm_num) hR (fun _ : Fin 2 => (1 : ℝ))
      (fun _ => by norm_num)).1
    simp only [Fin.sum_univ_two, Fin.prod_univ_two] at h
    exact top_unique (not_lt.mp (fun ht => by linarith [h.mp ht]))

end UV.SharedDepthPowerBudget
