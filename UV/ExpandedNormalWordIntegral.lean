import UV.ExpandedNormalWordIntegralBounds

/-!
The continuous block-integral criterion used after normal-word contraction.
All dyadic comparability and decomposition steps are proved for the actual
kernel, using product Lebesgue measure on the finite-dimensional space.
-/

noncomputable section

open scoped BigOperators
open MeasureTheory Set

namespace UV.ExpandedNormalWord

variable {B E : Type*} [Fintype B] [Fintype E]

def boxIntegral (d : B → ℝ) (src dst : E → B) (k : B → ℕ) : ℝ :=
  ∫ x in dyadicBox k, blockKernel d src dst x

theorem integrableOn_blockKernel_dyadicBox
    (d : B → ℝ) (src dst : E → B) (k : B → ℕ) :
    IntegrableOn (blockKernel d src dst) (dyadicBox k) := by
  have hc : IntegrableOn
      (fun _ : B → ℝ => upperBoxConstant d (Fintype.card E) * baseKernel d src dst k)
      (dyadicBox k) := integrableOn_const (dyadicBox_volume_ne_top k)
  apply hc.mono' ((continuousOn_blockKernel_dyadicBox d src dst k).aestronglyMeasurable
    (measurableSet_dyadicBox k))
  apply (ae_restrict_iff' (measurableSet_dyadicBox k)).mpr
  exact Filter.Eventually.of_forall fun x hx => by
    rw [Real.norm_eq_abs, abs_of_pos (blockKernel_pos_on_domain d src dst
      (dyadicBox_subset_domain k hx))]
    exact (blockKernel_dyadicBox_bounds d src dst k hx).2

theorem boxIntegral_nonneg (d : B → ℝ) (src dst : E → B) (k : B → ℕ) :
    0 ≤ boxIntegral d src dst k := by
  apply setIntegral_nonneg (measurableSet_dyadicBox k)
  intro x hx
  exact (blockKernel_pos_on_domain d src dst (dyadicBox_subset_domain k hx)).le

theorem integral_norm_blockKernel_dyadicBox
    (d : B → ℝ) (src dst : E → B) (k : B → ℕ) :
    (∫ x in dyadicBox k, ‖blockKernel d src dst x‖) = boxIntegral d src dst k := by
  apply setIntegral_congr_fun (measurableSet_dyadicBox k)
  intro x hx
  exact Real.norm_of_nonneg
    (blockKernel_pos_on_domain d src dst (dyadicBox_subset_domain k hx)).le

theorem boxIntegral_dyadic_bounds (d : B → ℝ) (src dst : E → B) (k : B → ℕ) :
    lowerBoxConstant d * dyadicWeight d src dst k ≤ boxIntegral d src dst k ∧
      boxIntegral d src dst k ≤ upperBoxConstant d (Fintype.card E) * dyadicWeight d src dst k := by
  have hl : IntegrableOn
      (fun _ : B → ℝ => lowerBoxConstant d * baseKernel d src dst k) (dyadicBox k) :=
    integrableOn_const (dyadicBox_volume_ne_top k)
  have hu : IntegrableOn
      (fun _ : B → ℝ => upperBoxConstant d (Fintype.card E) * baseKernel d src dst k)
      (dyadicBox k) := integrableOn_const (dyadicBox_volume_ne_top k)
  have hf := integrableOn_blockKernel_dyadicBox d src dst k
  have hL := setIntegral_mono_on hl hf (measurableSet_dyadicBox k)
    (fun x hx => (blockKernel_dyadicBox_bounds d src dst k hx).1)
  have hU := setIntegral_mono_on hf hu (measurableSet_dyadicBox k)
    (fun x hx => (blockKernel_dyadicBox_bounds d src dst k hx).2)
  simp only [setIntegral_const, smul_eq_mul, measureReal_def, dyadicBox_volume_toReal] at hL hU
  constructor
  · calc
      _ = boxVolume k * (lowerBoxConstant d * baseKernel d src dst k) := by
        rw [←boxVolume_mul_baseKernel]
        ring
      _ ≤ _ := hL
  · calc
      _ ≤ boxVolume k * (upperBoxConstant d (Fintype.card E) * baseKernel d src dst k) := hU
      _ = _ := by rw [←boxVolume_mul_baseKernel]; ring

theorem integrableOn_blockKernel_iff_summable_dyadicWeight
    (d : B → ℝ) (src dst : E → B) :
    IntegrableOn (blockKernel d src dst) blockDomain ↔ Summable (dyadicWeight d src dst) := by
  classical
  constructor
  · intro hf
    have hf' : IntegrableOn (blockKernel d src dst) (⋃ k : B → ℕ, dyadicBox k) := by
      simpa only [dyadicBoxes_cover] using hf
    have hs : Summable (boxIntegral d src dst) :=
      (hasSum_integral_iUnion (fun k => measurableSet_dyadicBox k) dyadicBoxes_disjoint hf').summable
    have hs' := hs.div_const (lowerBoxConstant d)
    apply Summable.of_nonneg_of_le (fun k => (dyadicWeight_pos d src dst k).le) _ hs'
    intro k
    apply (le_div_iff₀ (lowerBoxConstant_pos d)).mpr
    simpa only [mul_comm] using (boxIntegral_dyadic_bounds d src dst k).1
  · intro hs
    have hi := fun k => integrableOn_blockKernel_dyadicBox d src dst k
    have hn : Summable (fun k : B → ℕ => ∫ x in dyadicBox k, ‖blockKernel d src dst x‖) := by
      apply Summable.of_nonneg_of_le
        (fun k => integral_nonneg fun _ => norm_nonneg _) _
        (hs.mul_left (upperBoxConstant d (Fintype.card E)))
      intro k
      rw [integral_norm_blockKernel_dyadicBox]
      exact (boxIntegral_dyadic_bounds d src dst k).2
    simpa only [dyadicBoxes_cover] using integrableOn_iUnion_of_summable_integral_norm hi hn

/-- The continuous, necessary-and-sufficient block criterion with arbitrary
real vertex degrees and arbitrary finite edge multiplicities. -/
theorem integrableOn_blockKernel_iff_subset_cost_negative [DecidableEq B]
    (d : B → ℝ) (src dst : E → B) :
    IntegrableOn (blockKernel d src dst) blockDomain ↔
      ∀ S : Finset B, S.Nonempty → subsetCost d src dst S < 0 := by
  rw [integrableOn_blockKernel_iff_summable_dyadicWeight, summable_dyadicWeight_iff]

theorem integrableOn_blockKernel_iff_internal_edge_count [DecidableEq B]
    (d : B → ℝ) (src dst : E → B) :
    IntegrableOn (fun x : B → ℝ =>
      (∏ v, x v ^ (d v - 1)) * ∏ e, min (x (src e)) (x (dst e))) blockDomain ↔
      ∀ S : Finset B, S.Nonempty →
        (∑ v ∈ S, d v) +
          ((Finset.univ.filter fun e => src e ∈ S ∧ dst e ∈ S).card : ℝ) < 0 := by
  simpa only [blockKernel, subsetCost_eq_sum_add_internal_edge_count] using
    (integrableOn_blockKernel_iff_subset_cost_negative d src dst)

theorem not_integrableOn_blockKernel_of_nonnegative_subset [DecidableEq B]
    (d : B → ℝ) (src dst : E → B) (S : Finset B) (hS : S.Nonempty)
    (hcost : 0 ≤ subsetCost d src dst S) :
    ¬IntegrableOn (blockKernel d src dst) blockDomain := by
  rw [integrableOn_blockKernel_iff_summable_dyadicWeight]
  exact not_summable_dyadicWeight_of_nonnegative_subset d src dst S hS hcost

theorem two_opposite_shifts_block_integral_iff (p q : ℝ) :
    IntegrableOn (blockKernel (fun _ : Fin 1 => 1 + (p + q - 16) / 3)
      (fun _ : Fin 1 => (0 : Fin 1)) (fun _ : Fin 1 => (0 : Fin 1))) blockDomain ↔
      p + q < 10 := by
  rw [integrableOn_blockKernel_iff_summable_dyadicWeight, two_opposite_shifts_dyadic_iff]

theorem four_alternating_shifts_block_integral_iff (P Q : ℝ) :
    IntegrableOn (blockKernel
      (fun v : Fin 2 => if v = 0 then (P - 13) / 3 else (Q - 13) / 3)
      (fun _ : Fin 2 => (0 : Fin 2)) (fun _ : Fin 2 => (1 : Fin 2))) blockDomain ↔
      P < 13 ∧ Q < 13 ∧ P + Q < 20 := by
  rw [integrableOn_blockKernel_iff_summable_dyadicWeight, four_alternating_shifts_dyadic_iff]

end UV.ExpandedNormalWord
