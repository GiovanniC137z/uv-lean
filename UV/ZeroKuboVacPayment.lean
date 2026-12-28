import UV.ZeroKuboVacStrength
import UV.ZeroKuboVacUniformMark
import UV.ZeroKuboVacUnroll

/-! Per-shape estimates for the actual slab and the joint white norm. The volume factor occurs only in the unmarked estimate. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {R U σ : ℝ} (hr : 0<R) (hs : 0<σ)
    {B : Background R} (hB : Control B U)
    (L m g : ℝ) {n : ℕ} (w : Wind) (d : Walk n)

theorem slab_le (L R : ℝ) : slab L R ≤ full R := by
  have hp : full R=volume.restrict (region R) := by
    rw [full,box,region,Measure.volume_eq_prod,←Measure.prod_restrict,Measure.restrict_univ]
  rw [hp]
  exact Measure.restrict_mono (Set.prod_mono (subset_univ _) (Subset.refl _)) le_rfl

include hs in
theorem mass_payment (R : ℝ) :
    (∫⁻ _ : Step, ENNReal.ofReal |sign m σ g (ringWalk R w d)| ∂slab L R) ≤
      ENNReal.ofReal ((slab L R).real univ)*ENNReal.ofReal (cost m σ g R w d) := by
  rw [lintegral_const,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),mul_comm]
  exact mul_le_mul_left' (ENNReal.ofReal_le_ofReal (no_marks hs R m g w d)) _

include hr hs hB in
theorem mark_payment :
    (∫⁻ z, ENNReal.ofReal (|sign m σ g (ringWalk R w d)| *
      current B (ringWalk R w d) z ^2) ∂slab L R) ≤
      ENNReal.ofReal (52192*U)*ENNReal.ofReal (cost m σ g R w d) := by
  let D := ringWalk R w d
  have ht := physical_square hr hB (ring_closed R w d)
  apply (lintegral_mono' (slab_le L R) le_rfl).trans
  simp_rw [ENNReal.ofReal_mul (abs_nonneg _)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ←ofReal_integral_eq_lintegral_ofReal ht.1 (ae_of_all _ fun _ => sq_nonneg _),
    ← ENNReal.ofReal_mul (abs_nonneg _),← ENNReal.ofReal_mul (mul_nonneg (by norm_num) hB.nn)]
  refine ENNReal.ofReal_le_ofReal (le_trans (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)) ?_)
  apply le_trans _ (mul_le_mul_of_nonneg_left (payment hs R m g w d)
    (mul_nonneg (by norm_num) hB.nn))
  have hn : (1+((n+1:ℕ):ℝ))^2≤4*(1+(n:ℝ))^2 := by push_cast;nlinarith [Nat.cast_nonneg (α:=ℝ) n,sq_nonneg (n:ℝ)]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ)≤13048))
      (show 0≤size D ^4 by positivity)) hB.nn) (abs_nonneg _))
  exact le_of_eq (by unfold D;ring)

end UV.SlabPhoton.Vacuum
