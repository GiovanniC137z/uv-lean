import UV.ClosedReturnChargeOrders
import Mathlib.Analysis.Calculus.DSlope

/-! Passage from the quadratic hopping coefficient of the partition to its
vacuum logarithm and connected source quotient, with only a quadratic germ. -/
noncomputable section
namespace UV.ClosedReturn
open Filter Real MeasureTheory
open scoped Topology

/-- A positive zero-hop partition and a raw quadratic coefficient suffice.
This includes remainders o(g²) without assuming a convergent hopping series. -/
theorem quadratic_hopping_log (Z : ℝ→ℝ) (c : ℝ) (positive : 0<Z 0)
    (quad : Tendsto (fun g => (Z g-Z 0)/g^2) (𝓝[≠] 0) (𝓝 c)) :
    Tendsto (fun g => (log (Z g)-log (Z 0))/g^2) (𝓝[≠] 0) (𝓝 (c/Z 0)) := by
  have small : Tendsto (fun g : ℝ => g^2) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:={0}ᶜ))).pow 2
  have rep := ((quad.mul small).add_const (Z 0)).congr' (f₂:=Z) (by
    filter_upwards [self_mem_nhdsWithin] with g hg
    change g≠0 at hg
    field_simp; ring)
  simp only [mul_zero,zero_add] at rep
  have slope := (continuousAt_dslope_same.mpr (hasDerivAt_log positive.ne').differentiableAt).tendsto.comp rep
  rw [dslope_same,deriv_log] at slope
  have conclusion := quad.mul slope
  rw [←div_eq_mul_inv] at conclusion
  apply conclusion.congr
  intro g
  change (Z g-Z 0)/g^2*dslope log (Z 0) (Z g)=(log (Z g)-log (Z 0))/g^2
  rw [←sub_smul_dslope log (Z 0) (Z g),smul_eq_mul]
  ring

/-- Source normalization uses the same positive two-hop measure in the
sourced and unsourced raw partition coefficients. Their free factors may
differ. The quadratic connected coefficient is exactly the subtracted probe. -/
theorem normalized_hopping_return {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Y L : Ω→ℝ) (Z : ℝ→ℝ→ℝ) (e : ℝ) (positive : ∀ s, 0<Z s 0)
    (raw : ∀ s, Tendsto (fun g => (Z s g-Z s 0)/g^2) (𝓝[≠] 0)
      (𝓝 (Z s 0*∫ ω,exp (-(e^2*Y ω))*cos (s*(e*L ω)) ∂μ))) (s : ℝ) :
    Tendsto (fun g => ((log (Z s g)-log (Z 0 g))-(log (Z s 0)-log (Z 0 0)))/g^2)
      (𝓝[≠] 0) (𝓝 (connectedProbe μ Y L e s)) := by
  have lim t := quadratic_hopping_log (Z t) _ (positive t) (raw t)
  simp only [mul_div_cancel_left₀ _ (positive _).ne'] at lim
  have h := (lim s).sub (lim 0)
  simp only [zero_mul,cos_zero,mul_one] at h
  simp only [connectedProbe,positiveTransform,one_mul]
  apply h.congr
  intro g
  dsimp
  ring

end UV.ClosedReturn
