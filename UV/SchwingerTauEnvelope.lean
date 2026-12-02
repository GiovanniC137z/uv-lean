import UV.SchwingerParameterIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-! Integrating the literal selected Schwinger majorant produces the
source's sum of inverse-moment factors. -/
noncomputable section
open MeasureTheory Set Real
open scoped BigOperators

namespace UV

def alphaEnvelopeConstant (E : ℝ → ℝ) (a α0 K γ : ℝ) : ℝ :=
  K / (γ - 1) * a ^ (2 - 2 * γ) + α0 ^ (-γ) * (∫ α : ℝ in Ioi 0, E α)

theorem alphaEnvelopeConstant_nonneg {E : ℝ → ℝ} {a α0 K γ : ℝ}
    (ha : 0 ≤ a) (hα0 : 0 < α0) (hγ : 1 < γ)
    (hpos : ∀ α, 0 < α → 0 ≤ E α) (hK : ∀ α ∈ Ioc 0 α0, E α ≤ K) :
    0 ≤ alphaEnvelopeConstant E a α0 K γ := by
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hK0 : 0 ≤ K := (hpos α0 hα0).trans (hK α0 ⟨hα0, le_rfl⟩)
  have hI : 0 ≤ ∫ α : ℝ in Ioi 0, E α := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with α hα
    exact hpos α hα
  unfold alphaEnvelopeConstant
  positivity

/-- The actual alpha integral is bounded by the source h_(gamma-1)(tau),
with an explicit constant depending only on the fixed source data. -/
theorem schwinger_alpha_hpower_bound {E : ℝ → ℝ} {a α0 K γ τ : ℝ}
    (hE : IntegrableOn E (Ioi 0)) (hpos : ∀ α, 0 < α → 0 ≤ E α)
    (hα0 : 0 < α0) (hK : ∀ α ∈ Ioc 0 α0, E α ≤ K)
    (ha : 0 < a) (hγ : 1 < γ) (hτ : 0 < τ) :
    (∫ α : ℝ in Ioi 0, E α / (α + a ^ 2 * τ) ^ γ) ≤
      alphaEnvelopeConstant E a α0 K γ * (1 + τ ^ (-(γ - 1))) := by
  have h := (schwinger_alpha_envelope_bound hE hpos hα0 hK hγ
    (show 0 < a ^ 2 * τ by positivity)).2
  have he : (a ^ 2 * τ) ^ (1 - γ) = a ^ (2 - 2 * γ) * τ ^ (-(γ - 1)) := by
    rw [Real.mul_rpow (sq_nonneg a) hτ.le, ← Real.rpow_natCast a 2,
      ← Real.rpow_mul ha.le]
    congr 1 <;> congr 1 <;> ring
  rw [he] at h
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hK0 : 0 ≤ K := (hpos α0 hα0).trans (hK α0 ⟨hα0, le_rfl⟩)
  have hI : 0 ≤ ∫ α : ℝ in Ioi 0, E α := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with α hα
    exact hpos α hα
  have hA : 0 ≤ K / (γ - 1) * a ^ (2 - 2 * γ) := by positivity
  have hB : 0 ≤ α0 ^ (-γ) * ∫ α : ℝ in Ioi 0, E α := by positivity
  have ht0 : 0 ≤ τ ^ (-(γ - 1)) := Real.rpow_nonneg hτ.le _
  unfold alphaEnvelopeConstant
  nlinarith [mul_nonneg hB ht0]

def schwingerWidthLine (E : ℝ → ℝ) (a τ γ α : ℝ) : ℝ :=
  E α / (α + a ^ 2 * τ) ^ γ

def selectedSchwingerParameter {ι : Type*} [Fintype ι]
    (E : ι → ℝ → ℝ) (a τ : ι → ℝ) (r : ℝ) (α : ι → ℝ) : ℝ :=
  (∏ i, schwingerWidthLine (E i) (a i) (τ i) 2 (α i)) *
    (1 + ∑ j, (α j + (a j) ^ 2 * τ j) ^ (-r))

def selectedTauEnvelope {ι : Type*} [Fintype ι] [DecidableEq ι]
    (τ : ι → ℝ) (r : ℝ) : ℝ :=
  (∏ i, (1 + (τ i) ^ (-1 : ℝ))) + ∑ j,
    (1 + (τ j) ^ (-(1 + r))) * ∏ i ∈ Finset.univ.erase j, (1 + (τ i) ^ (-1 : ℝ))

theorem schwingerWidthLine_extra_power {E : ℝ → ℝ} {a τ α r : ℝ}
    (hw : 0 < α + a ^ 2 * τ) :
    schwingerWidthLine E a τ 2 α * (α + a ^ 2 * τ) ^ (-r) =
      schwingerWidthLine E a τ (2 + r) α := by
  unfold schwingerWidthLine
  rw [Real.rpow_add hw, Real.rpow_neg hw.le]
  ring

theorem selectedSchwingerParameter_expansion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → ℝ → ℝ) (a τ : ι → ℝ) (r : ℝ) (α : ι → ℝ)
    (hw : ∀ i, 0 < α i + (a i) ^ 2 * τ i) :
    selectedSchwingerParameter E a τ r α =
      (∏ i, schwingerWidthLine (E i) (a i) (τ i) 2 (α i)) +
      ∑ j, ∏ i, schwingerWidthLine (E i) (a i) (τ i) (if i = j then 2 + r else 2) (α i) := by
  unfold selectedSchwingerParameter
  rw [mul_add, mul_one, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_prod_erase Finset.univ
    (fun i => schwingerWidthLine (E i) (a i) (τ i) 2 (α i)) (Finset.mem_univ j)]
  rw [← Finset.mul_prod_erase Finset.univ
    (fun i => schwingerWidthLine (E i) (a i) (τ i) (if i = j then 2 + r else 2) (α i))
    (Finset.mem_univ j)]
  simp only [ite_true]
  have hp : (∏ i ∈ Finset.univ.erase j,
      schwingerWidthLine (E i) (a i) (τ i) (if i = j then 2 + r else 2) (α i)) =
      ∏ i ∈ Finset.univ.erase j, schwingerWidthLine (E i) (a i) (τ i) 2 (α i) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [if_neg (Finset.ne_of_mem_erase hi)]
  rw [hp, mul_right_comm, schwingerWidthLine_extra_power (hw j)]

/-- Exact finite-product integration of the literal alpha majorant. -/
theorem selectedSchwingerParameter_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → ℝ → ℝ) (a α0 K τ : ι → ℝ) {r : ℝ}
    (hr : 0 ≤ r) (ha : ∀ i, 0 < a i) (hτ : ∀ i, 0 < τ i)
    (hE : ∀ i, IntegrableOn (E i) (Ioi 0))
    (hpos : ∀ i α, 0 < α → 0 ≤ E i α)
    (hα0 : ∀ i, 0 < α0 i) (hK : ∀ i, ∀ α ∈ Ioc 0 (α0 i), E i α ≤ K i) :
    (∫ α : ι → ℝ, selectedSchwingerParameter E a τ r α
      ∂Measure.pi (fun _ : ι => volume.restrict (Ioi 0))) =
      (∏ i, ∫ α : ℝ in Ioi 0, schwingerWidthLine (E i) (a i) (τ i) 2 α) +
      ∑ j, ∏ i, ∫ α : ℝ in Ioi 0,
        schwingerWidthLine (E i) (a i) (τ i) (if i = j then 2 + r else 2) α := by
  have hi (i : ι) (γ : ℝ) (hγ : 1 < γ) :
      IntegrableOn (schwingerWidthLine (E i) (a i) (τ i) γ) (Ioi 0) :=
    (schwinger_alpha_envelope_bound (hE i) (hpos i) (hα0 i) (hK i) hγ
      (mul_pos (sq_pos_of_pos (ha i)) (hτ i))).1
  have h0 := Integrable.fintype_prod (fun i => hi i 2 (by norm_num))
  have hj (j : ι) := Integrable.fintype_prod (fun i => hi i
    (if i = j then 2 + r else 2) (by split_ifs <;> linarith))
  have he : selectedSchwingerParameter E a τ r =ᵐ[
      Measure.pi (fun _ : ι => volume.restrict (Ioi 0))]
      fun α => (∏ i, schwingerWidthLine (E i) (a i) (τ i) 2 (α i)) +
        ∑ j, ∏ i, schwingerWidthLine (E i) (a i) (τ i) (if i = j then 2 + r else 2) (α i) := by
    have hα : ∀ᵐ (α : ι → ℝ) ∂Measure.pi (fun _ : ι => volume.restrict (Ioi 0)), ∀ i, 0 < α i :=
      MeasureTheory.ae_all_iff.mpr fun i =>
        (MeasureTheory.Measure.quasiMeasurePreserving_eval _ i).ae (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [hα] with α hα
    exact selectedSchwingerParameter_expansion E a τ r α
      (fun i => add_pos (hα i) (mul_pos (sq_pos_of_pos (ha i)) (hτ i)))
  rw [integral_congr_ae he, integral_add h0 (integrable_finset_sum _ fun j _ => hj j),
    integral_finset_sum _ fun j _ => hj j, integral_fintype_prod_eq_prod]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact integral_fintype_prod_eq_prod _

/-- The explicit fixed-data constant for the source tau majorant. -/
def selectedTauEnvelopeConstant {ι : Type*} [Fintype ι]
    (E : ι → ℝ → ℝ) (a α0 K : ι → ℝ) (r : ℝ) : ℝ :=
  ∏ i, max (alphaEnvelopeConstant (E i) (a i) (α0 i) (K i) 2)
    (alphaEnvelopeConstant (E i) (a i) (α0 i) (K i) (2 + r))

/-- The full alpha-integrated one-plus-sum majorant is bounded by exactly
the source product h1 plus one h_(1+r) per summand, at every positive tau vector. -/
theorem selectedSchwingerParameter_tau_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → ℝ → ℝ) (a α0 K τ : ι → ℝ) {r : ℝ}
    (hr : 0 ≤ r) (ha : ∀ i, 0 < a i) (hτ : ∀ i, 0 < τ i)
    (hE : ∀ i, IntegrableOn (E i) (Ioi 0))
    (hpos : ∀ i α, 0 < α → 0 ≤ E i α)
    (hα0 : ∀ i, 0 < α0 i) (hK : ∀ i, ∀ α ∈ Ioc 0 (α0 i), E i α ≤ K i) :
    (∫ α : ι → ℝ, selectedSchwingerParameter E a τ r α
      ∂Measure.pi (fun _ : ι => volume.restrict (Ioi 0))) ≤
      selectedTauEnvelopeConstant E a α0 K r * selectedTauEnvelope τ r := by
  let C : ι → ℝ := fun i => max
    (alphaEnvelopeConstant (E i) (a i) (α0 i) (K i) 2)
    (alphaEnvelopeConstant (E i) (a i) (α0 i) (K i) (2 + r))
  have hprod (γ : ι → ℝ) (hγ : ∀ i, γ i = 2 ∨ γ i = 2 + r) :
      (∏ i, ∫ α : ℝ in Ioi 0, schwingerWidthLine (E i) (a i) (τ i) (γ i) α) ≤
        (∏ i, C i) * ∏ i, (1 + (τ i) ^ (-(γ i - 1))) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod
    · intro i _
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with α hα
      exact div_nonneg (hpos i α hα) (Real.rpow_nonneg
        (add_pos hα (mul_pos (sq_pos_of_pos (ha i)) (hτ i))).le _)
    · intro i _
      have hγ1 : 1 < γ i := by rcases hγ i with h | h <;> rw [h] <;> linarith
      have hi := schwinger_alpha_hpower_bound (hE i) (hpos i) (hα0 i) (hK i)
        (ha i) hγ1 (hτ i)
      have hci : alphaEnvelopeConstant (E i) (a i) (α0 i) (K i) (γ i) ≤ C i := by
        rcases hγ i with h | h
        · rw [h]; exact le_max_left _ _
        · rw [h]; exact le_max_right _ _
      exact hi.trans (mul_le_mul_of_nonneg_right hci
        (add_nonneg zero_le_one (Real.rpow_nonneg (hτ i).le _)))
  have hbase : (∏ i, ∫ α : ℝ in Ioi 0, schwingerWidthLine (E i) (a i) (τ i) 2 α) ≤
      (∏ i, C i) * ∏ i, (1 + (τ i) ^ (-1 : ℝ)) := by
    simpa only [show -((2 : ℝ) - 1) = -1 by norm_num]
      using hprod (fun _ => 2) (fun _ => Or.inl rfl)
  have hterm (j : ι) :
      (∏ i, ∫ α : ℝ in Ioi 0,
        schwingerWidthLine (E i) (a i) (τ i) (if i = j then 2 + r else 2) α) ≤
      (∏ i, C i) * ((1 + (τ j) ^ (-(1 + r))) *
        ∏ i ∈ Finset.univ.erase j, (1 + (τ i) ^ (-1 : ℝ))) := by
    have hi := hprod (fun i => if i = j then 2 + r else 2)
      (fun i => by by_cases hij : i = j <;> simp [hij])
    have he : (∏ i, (1 + (τ i) ^ (-((if i = j then 2 + r else 2) - 1)))) =
        (1 + (τ j) ^ (-(1 + r))) *
          ∏ i ∈ Finset.univ.erase j, (1 + (τ i) ^ (-1 : ℝ)) := by
      rw [← Finset.mul_prod_erase Finset.univ
        (fun i => 1 + (τ i) ^ (-((if i = j then 2 + r else 2) - 1))) (Finset.mem_univ j)]
      simp only [ite_true, show (2 : ℝ) + r - 1 = 1 + r by ring]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      simp only [if_neg (Finset.ne_of_mem_erase hi)]
      norm_num
    rw [he] at hi
    exact hi
  rw [selectedSchwingerParameter_integral E a α0 K τ hr ha hτ hE hpos hα0 hK]
  have h := add_le_add hbase (Finset.sum_le_sum (s := Finset.univ) fun j _ => hterm j)
  simpa only [selectedTauEnvelopeConstant, selectedTauEnvelope, C,
    mul_add, Finset.mul_sum] using h

/-- Absolute integrability of the actual selected alpha majorant, derived
before using its integral value. -/
theorem selectedSchwingerParameter_integrable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → ℝ → ℝ) (a α0 K τ : ι → ℝ) {r : ℝ}
    (hr : 0 ≤ r) (ha : ∀ i, 0 < a i) (hτ : ∀ i, 0 < τ i)
    (hE : ∀ i, IntegrableOn (E i) (Ioi 0))
    (hpos : ∀ i α, 0 < α → 0 ≤ E i α)
    (hα0 : ∀ i, 0 < α0 i) (hK : ∀ i, ∀ α ∈ Ioc 0 (α0 i), E i α ≤ K i) :
    Integrable (selectedSchwingerParameter E a τ r)
      (Measure.pi (fun _ : ι => volume.restrict (Ioi 0))) := by
  have hi (i : ι) (γ : ℝ) (hγ : 1 < γ) :
      IntegrableOn (schwingerWidthLine (E i) (a i) (τ i) γ) (Ioi 0) :=
    (schwinger_alpha_envelope_bound (hE i) (hpos i) (hα0 i) (hK i) hγ
      (mul_pos (sq_pos_of_pos (ha i)) (hτ i))).1
  have h0 := Integrable.fintype_prod (fun i => hi i 2 (by norm_num))
  have hj (j : ι) := Integrable.fintype_prod (fun i => hi i
    (if i = j then 2 + r else 2) (by split_ifs <;> linarith))
  apply (h0.add (integrable_finset_sum _ fun j _ => hj j)).congr
  have hα : ∀ᵐ (α : ι → ℝ) ∂Measure.pi (fun _ : ι => volume.restrict (Ioi 0)), ∀ i, 0 < α i :=
    MeasureTheory.ae_all_iff.mpr fun i =>
      (MeasureTheory.Measure.quasiMeasurePreserving_eval _ i).ae (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [hα] with α hα
  exact (selectedSchwingerParameter_expansion E a τ r α
    (fun i => add_pos (hα i) (mul_pos (sq_pos_of_pos (ha i)) (hτ i)))).symm

/-- All nonchord proper-time factors are retained. Grouping independent
selected and nonselected coordinates gives exactly their product of full
E-integrals; the literal selected tau envelope remains unchanged. -/
theorem fullSchwingerParameter_tau_bound {ι υ : Type*} [Fintype ι] [DecidableEq ι] [Fintype υ]
    (E : ι → ℝ → ℝ) (EU : υ → ℝ → ℝ) (a α0 K τ : ι → ℝ) {r : ℝ}
    (hr : 0 ≤ r) (ha : ∀ i, 0 < a i) (hτ : ∀ i, 0 < τ i)
    (hE : ∀ i, IntegrableOn (E i) (Ioi 0))
    (hpos : ∀ i α, 0 < α → 0 ≤ E i α)
    (hα0 : ∀ i, 0 < α0 i) (hK : ∀ i, ∀ α ∈ Ioc 0 (α0 i), E i α ≤ K i)
    (hEU : ∀ i, IntegrableOn (EU i) (Ioi 0))
    (hUpos : ∀ i α, 0 < α → 0 ≤ EU i α) :
    Integrable (fun p : (ι → ℝ) × (υ → ℝ) =>
      selectedSchwingerParameter E a τ r p.1 * ∏ i, EU i (p.2 i))
      ((Measure.pi (fun _ : ι => volume.restrict (Ioi 0))).prod
        (Measure.pi (fun _ : υ => volume.restrict (Ioi 0)))) ∧
    (∫ p : (ι → ℝ) × (υ → ℝ),
      (selectedSchwingerParameter E a τ r p.1 * ∏ i, EU i (p.2 i))
      ∂((Measure.pi (fun _ : ι => volume.restrict (Ioi 0))).prod
        (Measure.pi (fun _ : υ => volume.restrict (Ioi 0))))) ≤
      (selectedTauEnvelopeConstant E a α0 K r *
        ∏ i, ∫ α : ℝ in Ioi 0, EU i α) * selectedTauEnvelope τ r := by
  have hsel := selectedSchwingerParameter_integrable E a α0 K τ hr ha hτ hE hpos hα0 hK
  have hU := Integrable.fintype_prod hEU
  refine ⟨hsel.mul_prod hU, ?_⟩
  rw [integral_prod_mul (selectedSchwingerParameter E a τ r)
    (fun α : υ → ℝ => ∏ i, EU i (α i)), integral_fintype_prod_eq_prod]
  have hU0 : 0 ≤ ∏ i, ∫ α : ℝ in Ioi 0, EU i α := by
    apply Finset.prod_nonneg
    intro i _
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with α hα
    exact hUpos i α hα
  have h := mul_le_mul_of_nonneg_right
    (selectedSchwingerParameter_tau_bound E a α0 K τ hr ha hτ hE hpos hα0 hK) hU0
  convert h using 1
  ring

end UV
