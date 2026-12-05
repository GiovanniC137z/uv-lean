import UV.ShiftedSelectorGraph
import UV.ContinuationGraph

/-! From the inverse moments of a shared-depth law to the selected-line
bound. The graph remainder includes every unselected line, vertex and
contact. Loop momenta stay in the four intrinsic Euclidean coordinates. -/

noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal BigOperators

namespace UV.RevisionJointHeat
variable {ι A : Type*} [Fintype ι] [Fintype A]

private theorem shifted_joint_positive (w : Measure ℝ) [IsFiniteMeasure w] (hw : ∀ᵐ r ∂w, 0 < r)
    (M : ι → ℝ) : ∀ᵐ x ∂shiftedJointLaw w M, ∀ j, 0 < x j := by
  rw [ae_all_iff]
  intro j
  let s : Set (ι → ℝ) := (fun x => x j) ⁻¹' Iic (0:ℝ)
  have hs : MeasurableSet s := (measurable_pi_apply j) measurableSet_Iic
  rw [ae_iff, show {x : ι → ℝ | ¬ 0 < x j} = s by ext x; simp [s],
    ← lintegral_indicator_one hs, shifted_joint_disintegration w hw M (s.indicator (1 : (ι → ℝ) → ℝ≥0∞)) (measurable_const.indicator hs)]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [hw] with r hr
  rw [lintegral_indicator_one hs]
  exact Measure.pi_eval_preimage_null _ (oqedHeatMeasure_nonnegative_support (show 0 < 2*r by positivity) _)

/-- It suffices to supply the depth moment `2L + ∑ dⱼ` for each monomial
of the complete numerator envelope. No upper cutoff on the depth is used. -/
theorem shifted_gaussian_budget (w : Measure ℝ) [IsProbabilityMeasure w] (hw : ∀ᵐ r ∂w, 0 < r)
    (M : ι → ℝ) (hM : ∀ j, 0 ≤ M j) (c : A → ℝ) (d : A → ι → ℝ) (hd : ∀ a j, 0 ≤ d a j)
    (hcost : ∀ a, inverseMoment w (2*(Fintype.card ι:ℝ) + ∑ j,d a j) < ⊤) :
    Integrable (jointBudget (fun j x => x j) d (fun a _ => c a)) (shiftedJointLaw w M) := by
  classical
  let degree := fun a j (choice : Fin 2) => if choice = 0 then 0 else d a j
  have hpos := shifted_joint_positive w hw M
  have term (a : A) (choice : ι → Fin 2) :
      Integrable (fun x : ι → ℝ => ∏ j, gaussianBudget (degree a j (choice j)) (x j)) (shiftedJointLaw w M) := by
    let u := fun j => 1 + degree a j (choice j)/2
    have hdeg j : 0 ≤ degree a j (choice j) ∧ degree a j (choice j) ≤ d a j := by
      dsimp [degree]; split_ifs <;> simp [hd]
    have hu j : 0 < u j := by dsimp [u]; linarith [(hdeg j).1]
    have horder : 2*∑ j,u j ≤ 2*(Fintype.card ι:ℝ) + ∑ j, d a j := by
      dsimp [u]
      rw [Finset.sum_add_distrib, ← Finset.sum_div]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      linarith [Finset.sum_le_sum (s:=Finset.univ) (fun j _ => (hdeg j).2)]
    have hI := (shifted_joint_finite_iff w hw M u hM hu).mpr
      (inverseMoment_lower_order_finite w (mul_nonneg two_pos.le (Finset.sum_nonneg fun j _ => (hu j).le)) horder (hcost a))
    let f := fun x : ι → ℝ => ∏ j, x j ^ (-u j)
    have hf : Measurable f := Finset.measurable_prod _ (fun j _ => (measurable_pi_apply j).pow_const _)
    have hposprod : ∀ᵐ x ∂shiftedJointLaw w M, 0 ≤ f x :=
      hpos.mono fun x hx => Finset.prod_nonneg fun j _ => rpow_nonneg (hx j).le _
    have hi : Integrable f (shiftedJointLaw w M) := by
      apply (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable hposprod).mp
      convert hI.ne using 1
      apply lintegral_congr_ae
      filter_upwards [hpos] with x hx
      exact ENNReal.ofReal_prod_of_nonneg (fun j _ => rpow_nonneg (hx j).le _)
    change Integrable (fun x : ι → ℝ => ∏ j, (π^2 * Gamma (u j)) * x j^(-u j)) _
    simp_rw [Finset.prod_mul_distrib (s:=Finset.univ) (f:=fun j => π^2 * Gamma (u j))]
    exact hi.const_mul _
  unfold jointBudget
  apply integrable_finset_sum
  intro a _
  apply Integrable.const_mul
  have he (x : ι → ℝ) : (∏ j, (gaussianBudget 0 (x j) + gaussianBudget (d a j) (x j))) =
      ∑ choice : ι → Fin 2, ∏ j, gaussianBudget (degree a j (choice j)) (x j) := by
    simpa [Fin.sum_univ_two, degree] using Fintype.prod_sum (fun j (i : Fin 2) => gaussianBudget (degree a j i) (x j))
  simp_rw [he]
  exact integrable_finset_sum _ fun B _ => term a B

/-- Invertible selected routing on a locked Euclidean copy. Uniform control
of the complete remainder and the depth moments supply the joint bound
and Fubini identity with the Fourier and determinant factors displayed. -/
theorem shifted_graph_bound {P F : Type*} [DecidableEq ι] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (w : Measure ℝ) [IsProbabilityMeasure w] (hw : ∀ᵐ r ∂w, 0 < r)
    (M m : ι → ℝ) (hM : ∀ j, 0 ≤ M j) (c : A → ℝ) (hc : ∀ a, 0 ≤ c a)
    (d : A → ι → ℝ) (hd : ∀ a j, 0 ≤ d a j)
    (hcost : ∀ a, inverseMoment w (2*(Fintype.card ι:ℝ) + ∑ j,d a j) < ⊤)
    (C : Matrix ι ι ℝ) (e : (ι → LoopMomentum) ≃L[ℝ] (ι → LoopMomentum))
    (he : LinearMap.toMatrix (loopProductBasis ι) (loopProductBasis ι) e.toLinearMap =
      Matrix.kronecker C (1 : Matrix (Fin 4) (Fin 4) ℝ))
    (b : P → ι → LoopMomentum) (R : P → (ι → ℝ) → (ι → LoopMomentum) → F)
    (hR : ∀ p, StronglyMeasurable (Function.uncurry (R p)))
    (hbound : ∀ p x q, ‖R p x q‖ ≤ ∑ a, c a * ∏ j, (1 + ‖q j‖^(d a j))) (p : P) :
    let ρ := shiftedJointLaw w M
    let μ := Measure.pi fun _ : ι => (volume : Measure LoopMomentum)
    let ω := (2*π)^(4*Fintype.card ι)
    let f := heatGraph (fun j x => x j) m e b R p
    Integrable f (ρ.prod μ) ∧
      (∫ x, (∫ k, ‖f (x,k)‖/ω ∂μ) ∂ρ) ≤
        |C.det|^(-4:ℝ)/ω * ∫ x, jointBudget (fun j ell => ell j) d (fun a _ => c a) x ∂ρ ∧
      (∫ x, (∫ k, f (x,k) ∂μ) ∂ρ) = ∫ k, (∫ x, f (x,k) ∂ρ) ∂μ := by
  letI := shifted_joint_probability w hw M hM
  exact joint_heat_selected_lines (shiftedJointLaw w M) (fun j x => x j) m d (fun a _ => c a)
    (shifted_joint_positive w hw M) measurable_pi_apply hd (fun a _ => hc a) C e he b R hR hbound
    (shifted_gaussian_budget w hw M hM c d hd hcost) p

end UV.RevisionJointHeat
