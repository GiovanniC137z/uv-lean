import UV.ShapeResponse

/-! Strict positivity of the four-dimensional soft response. Removing one point from the positivity set of a continuous nonzero spectrum costs no volume. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
open UV.HeatLinkDeterminant UV.HeatLinkMarks
namespace UV.FixedShape
local notation "V" => OSFourSpace
variable {a m δ σ : ℝ}



variable {S : V → ℝ} {C : ℝ}
theorem Isotropic.finite (h : Isotropic S C) (ha : 0<a) : Integrable (averaged a S) := by
  have hc := h.cont.measurable
  apply ((continuum_soft_edge_budgets ha).1.const_mul (3/4*C+3/2*C)).mono'
    (by apply Measurable.aestronglyMeasurable; unfold averaged photon; fun_prop)
  filter_upwards with p
  have h0 := h.positive 0
  have hp := h.positive p
  have hn : 0≤photon a p := by unfold photon; positivity
  rw [averaged,Real.norm_of_nonneg (by positivity),mul_comm _ (photon a p)]
  gcongr <;> apply h.bound

theorem Isotropic.strict (h : Isotropic S C) (ha : 0<a) (hs : S≠0) :
    0 < (∫ p,averaged a S p)/(2*π)^4 := by
  obtain ⟨y,hy⟩ := Function.ne_iff.mp hs
  have hn (p : V) : 0≤averaged a S p := by
    have := h.positive p
    have := h.positive 0
    unfold averaged photon
    positivity
  apply div_pos _ (by positivity)
  apply (integral_pos_iff_support_of_nonneg hn (h.finite ha)).mpr
  have hμ : 0 < volume (S ⁻¹' Ioi 0) :=
    (isOpen_Ioi.preimage h.cont).measure_pos volume ⟨y,(h.positive y).lt_of_ne (Ne.symm hy)⟩
  apply hμ.trans_le
  apply measure_mono_ae
  filter_upwards [show ∀ᵐ x : V ∂volume, x≠0 by simp [ae_iff]] with x hx
  intro hm
  have hp : 0 < S x := hm
  exact (show 0 < averaged a S x by
    unfold averaged photon
    have h' : 0 ≤ S 0 := h.positive 0
    positivity).ne'

end UV.FixedShape
