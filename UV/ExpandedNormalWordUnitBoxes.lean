import UV.ExpandedNormalWordIntegralShift
import Mathlib.Algebra.Order.Floor.Semiring

/-! A unit-box partition of the positive depth variables. The general
comparison lemma below is used only after explicit bounds for the mixed
charged/neutral kernel have been proved in the following modules.
-/

noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace UV.ExpandedNormalWord

variable {B : Type*} [Fintype B]

def unitBox (k : B → ℕ) : Set (B → ℝ) :=
  Set.pi Set.univ fun v => Ico (k v : ℝ) ((k v : ℝ) + 1)

omit [Fintype B] in
theorem mem_unitBox {k : B → ℕ} {x : B → ℝ} :
    x ∈ unitBox k ↔ ∀ v, (k v : ℝ) ≤ x v ∧ x v < (k v : ℝ) + 1 := by
  simp only [unitBox, mem_pi, mem_univ, mem_Ico, true_implies]

theorem measurableSet_unitBox (k : B → ℕ) : MeasurableSet (unitBox k) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

omit [Fintype B] in
theorem unitBox_subset_domain (k : B → ℕ) : unitBox k ⊆ nonnegativeBlockDomain := by
  intro x hx v _
  exact (Nat.cast_nonneg (k v)).trans (mem_unitBox.mp hx v).1

omit [Fintype B] in
theorem unitBoxes_cover : (⋃ k : B → ℕ, unitBox k) = nonnegativeBlockDomain := by
  ext x
  constructor
  · intro hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    exact unitBox_subset_domain k hk
  · intro hx
    apply mem_iUnion.mpr
    refine ⟨fun v => Nat.floor (x v), mem_unitBox.mpr ?_⟩
    intro v
    exact ⟨Nat.floor_le (hx v (mem_univ v)), Nat.lt_floor_add_one (x v)⟩

omit [Fintype B] in
theorem unitBoxes_disjoint :
    Pairwise (fun k l : B → ℕ => Disjoint (unitBox k) (unitBox l)) := by
  intro k l hkl
  apply Set.disjoint_left.mpr
  intro x hx hy
  apply hkl
  funext v
  have hk := mem_unitBox.mp hx v
  have hl := mem_unitBox.mp hy v
  apply le_antisymm
  · by_contra h
    have hn : l v + 1 ≤ k v := by omega
    have hc : (l v : ℝ) + 1 ≤ (k v : ℝ) := by exact_mod_cast hn
    linarith
  · by_contra h
    have hn : k v + 1 ≤ l v := by omega
    have hc : (k v : ℝ) + 1 ≤ (l v : ℝ) := by exact_mod_cast hn
    linarith

theorem unitBox_volume (k : B → ℕ) : volume (unitBox k) = 1 := by
  simp [unitBox, Real.volume_pi_Ico]

theorem unitBox_volume_ne_top (k : B → ℕ) : volume (unitBox k) ≠ ⊤ := by
  rw [unitBox_volume]
  simp

def unitBoxIntegral (f : (B → ℝ) → ℝ) (k : B → ℕ) : ℝ :=
  ∫ x in unitBox k, f x

/-- Integrability and sampling are equivalent once an actual kernel has
positive uniform unit-box comparison constants. Measurability, the box
partition, its disjointness, and its exact volumes are all handled here. -/
theorem integrableOn_iff_summable_of_unitBox_bounds
    (f : (B → ℝ) → ℝ) (w : (B → ℕ) → ℝ) (L U : ℝ)
    (hf : Measurable f) (hf0 : ∀ x ∈ nonnegativeBlockDomain, 0 ≤ f x)
    (hw : ∀ k, 0 ≤ w k) (hL : 0 < L)
    (hb : ∀ k x, x ∈ unitBox k → L * w k ≤ f x ∧ f x ≤ U * w k) :
    IntegrableOn f nonnegativeBlockDomain ↔ Summable w := by
  classical
  have hlocal (k : B → ℕ) : IntegrableOn f (unitBox k) := by
    have hc : IntegrableOn (fun _ : B → ℝ => U * w k) (unitBox k) :=
      integrableOn_const (unitBox_volume_ne_top k)
    apply hc.mono' hf.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (measurableSet_unitBox k)] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 x (unitBox_subset_domain k hx))]
    exact (hb k x hx).2
  have hnorm (k : B → ℕ) :
      (∫ x in unitBox k, ‖f x‖) = unitBoxIntegral f k := by
    apply setIntegral_congr_fun (measurableSet_unitBox k)
    intro x hx
    exact Real.norm_of_nonneg (hf0 x (unitBox_subset_domain k hx))
  have hbound (k : B → ℕ) :
      L * w k ≤ unitBoxIntegral f k ∧ unitBoxIntegral f k ≤ U * w k := by
    have hlo : IntegrableOn (fun _ : B → ℝ => L * w k) (unitBox k) :=
      integrableOn_const (unitBox_volume_ne_top k)
    have hhi : IntegrableOn (fun _ : B → ℝ => U * w k) (unitBox k) :=
      integrableOn_const (unitBox_volume_ne_top k)
    have hl := setIntegral_mono_on hlo (hlocal k) (measurableSet_unitBox k)
      (fun x hx => (hb k x hx).1)
    have hu := setIntegral_mono_on (hlocal k) hhi (measurableSet_unitBox k)
      (fun x hx => (hb k x hx).2)
    simp only [setIntegral_const, smul_eq_mul, measureReal_def, unitBox_volume,
      ENNReal.toReal_one, one_mul] at hl hu
    exact ⟨hl, hu⟩
  constructor
  · intro hi
    have hi' : IntegrableOn f (⋃ k : B → ℕ, unitBox k) := by
      simpa only [unitBoxes_cover] using hi
    have hs : Summable (unitBoxIntegral f) :=
      (hasSum_integral_iUnion measurableSet_unitBox unitBoxes_disjoint hi').summable
    apply Summable.of_nonneg_of_le hw _ (hs.div_const L)
    intro k
    apply (le_div_iff₀ hL).mpr
    simpa only [mul_comm] using (hbound k).1
  · intro hs
    have hn : Summable (fun k : B → ℕ => ∫ x in unitBox k, ‖f x‖) := by
      apply Summable.of_nonneg_of_le
        (fun k => integral_nonneg fun _ => norm_nonneg _) _ (hs.mul_left U)
      intro k
      rw [hnorm]
      exact (hbound k).2
    simpa only [unitBoxes_cover] using
      integrableOn_iUnion_of_summable_integral_norm hlocal hn

end UV.ExpandedNormalWord
