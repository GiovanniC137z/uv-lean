import UV.MagneticRatePlaneBands

/-! Keep the continuous label of every translated Landau eigenfunction. The result holds pointwise in the root position and for either orientation of the field. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.HorizontalField.Cartesian

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.ExpandedRadialOperator UV.ContinueNormalHolonomy UV.QuarticTrace Real

open UV.RootMagnetic
variable {b : ℝ} (x : ℝ)

def weight (b x : ℝ) (n : ℕ) (k : ℝ) :=
  ‖normalizedLandauMode |b| n (x + k / b)‖ ^ 2 / (2 * π)

theorem weight_nonneg (b : ℝ) (n : ℕ) (k : ℝ) : 0 ≤ weight b x n k := by
  unfold weight; positivity

theorem continuous_weight (b : ℝ) (n : ℕ) : Continuous (weight b x n) := by
  have hn : Continuous (normalizedLandauMode |b| n) :=
    Complex.continuous_ofReal.comp (real_mode_smooth |b| n).continuous
  unfold weight
  fun_prop

theorem integrate_weight (hb : b ≠ 0) (n : ℕ) :
    Integrable (weight b x n) ∧ ∫ k,weight b x n k = |b| / (2 * π) := by
  have he : (∫ k,weight b x n k) = |b| / (2 * π) :=
    root_landau_level_density b x _ (root_landau_mode_norm (abs_pos.mpr hb) n)
  refine ⟨?_,he⟩
  by_contra h
  exact (by positivity : 0 < |b| / (2 * π)).ne' (he.symm.trans (integral_undef h))

end UV.HorizontalField.Cartesian
