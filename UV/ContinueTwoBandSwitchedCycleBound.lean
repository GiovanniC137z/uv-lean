import UV.ContinueTwoBandFourierCycles
import UV.ContinueTwoBandFourierSchurTest

/-! Quantitative absolute bounds on full vacuum cycles. Only one
kernel needs a pointwise bound. Every other link uses its true row
or column integral, independently of the cycle length. -/

noncomputable section
open MeasureTheory
namespace UV.SectorPlane.SlabKernel

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

theorem sew_uniform_bound (K L : Bounded X) {r B : ℝ} (hb : 0 ≤ B)
    (hr : ∀ x, (∫ z, ‖K.val x z‖ ∂μ) ≤ r) (hl : ∀ x y, ‖L.val x y‖ ≤ B) (x y : X) :
    ‖(sew μ K L).val x y‖ ≤ r*B := by
  apply (norm_integral_le_integral_norm _).trans
  have hi : Integrable (fun z => ‖K.val x z‖) μ := Integrable.of_bound
    ((K.measurable.comp (measurable_const.prodMk measurable_id)).norm.aestronglyMeasurable) K.bound
    (ae_of_all _ fun z => by simpa using K.bounded x z)
  apply (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hi.mul_const B)
    (ae_of_all _ fun z => (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hl z y) (norm_nonneg _)))).trans
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (hr x) hb

theorem closed_cycle_uniform_bound (P N : Bounded X) {r B : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ B)
    (hP : ∀ x, (∫ z, ‖P.val x z‖ ∂μ) ≤ r) (hN : ∀ x, (∫ z, ‖N.val x z‖ ∂μ) ≤ r)
    (hc : ∀ x, (∫ z, ‖N.val z x‖ ∂μ) ≤ r) (hB : ∀ x y, ‖P.val x y‖ ≤ B) (n : ℕ) :
    ‖∫ x, ∫ y, (oddChain μ P N n).val x y * N.val y x ∂μ ∂μ‖ ≤
      (μ.real Set.univ*B*r)*(r^2)^n := by
  have h (j : ℕ) : ∀ x y, ‖(oddChain μ P N j).val x y‖ ≤ (r^2)^j*B := by
    induction j with
    | zero => simpa only [oddChain,pow_zero,one_mul] using hB
    | succ j ih =>
      have hn := sew_uniform_bound μ N (oddChain μ P N j) (by positivity) hN ih
      intro x y
      apply (sew_uniform_bound μ P _ (by positivity) hP hn x y).trans_eq
      rw [pow_succ]; ring
  have hinner (x : X) : ‖∫ y, (oddChain μ P N n).val x y * N.val y x ∂μ‖ ≤ (r^2)^n*B*r := by
    have hi : Integrable (fun y => ‖N.val y x‖) μ := Integrable.of_bound
      ((N.measurable.comp (measurable_id.prodMk measurable_const)).norm.aestronglyMeasurable) N.bound
      (ae_of_all _ fun y => by simpa using N.bounded y x)
    apply (norm_integral_le_integral_norm _).trans
    apply (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hi.const_mul _)
      (ae_of_all _ fun y => (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (h n x y) (norm_nonneg _)))).trans
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hc x) (by positivity)
  apply (norm_integral_le_of_norm_le_const (ae_of_all _ hinner)).trans_eq
  ring

end UV.SectorPlane.SlabKernel
