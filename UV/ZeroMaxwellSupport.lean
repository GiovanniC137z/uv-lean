import UV.ZeroCylinderSupport

/-! Passing from the finite marginal to the support in a normed
space. A single finite set makes the remainder small on a set
of positive measure, without any assumption of uniform convergence
over all Gaussian samples. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.NextCurvatureLaw UV.HeatLinkMarks UV.HeatLinkGround
open UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.ResumeCurvatureRawBounds
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.ContinueCurvatureModes UV.HeatLinkMaxwell
open scoped Topology Classical ContDiff RealInnerProductSpace
namespace UV.RelativeSoft.FlatPhoton
attribute [local instance] Measure.Subtype.measureSpace
local notation "V" => OSFourSpace



open ProbabilityTheory

variable {E : Type} [NormedAddCommGroup E]
  (T : Sample → E) (F : Finset MeanZeroMode → Sample → E)
  (hf : ∀ S, Continuous (F S)) (hT : Measurable (fun X => ‖T X‖))
  (he : ∀ S X, X ∈ regularSet → T X = F S (mask (blocks S) X) + T (remove S X))
  (hl : ∀ X ∈ regularSet, Tendsto (fun S => F S (mask (blocks S) X)) atTop (𝓝 (T X)))

include he hl

theorem small_remainder {δ : ℝ} (hd : 0 < δ) (S₀ : Finset MeanZeroMode) :
    ∃ S ≥ S₀, commonGaussian 4 {X | ‖T (remove S X)‖ < δ} ≠ 0 := by
  by_contra! h
  have hh : ∀ᵐ X ∂commonGaussian 4,
      ∀ S : Finset MeanZeroMode, S₀ ≤ S → ¬ ‖T (remove S X)‖ < δ := by
    apply ae_all_iff.mpr
    intro S
    by_cases hs : S₀ ≤ S
    · have ha : ∀ᵐ X ∂commonGaussian 4, ¬ ‖T (remove S X)‖ < δ := by
        rw [ae_iff]
        simpa only [not_not] using h S hs
      exact ha.mono (fun _ hx _ => hx)
    · exact ae_of_all _ fun _ hs' => (hs hs').elim
  obtain ⟨X,hx,hbad⟩ := (regular_ae.and hh).exists
  obtain ⟨S,hS,hgood⟩ := ((eventually_ge_atTop S₀).and
    ((Metric.tendsto_nhds.mp (hl X hx)) δ hd)).exists
  apply hbad S hS
  rw [dist_comm,dist_eq_norm,he S X hx,add_sub_cancel_left] at hgood
  exact hgood

include hf hT in
theorem norm_support (Z : Sample) (z : E)
    (hz : Tendsto (fun S => F S (mask (blocks S) Z)) atTop (𝓝 z))
    {ε : ℝ} (hε : 0 < ε) : commonGaussian 4 {X | ‖T X - z‖ < ε} ≠ 0 := by
  obtain ⟨S₀,h₀⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.mp hz) _ (half_pos hε))
  obtain ⟨S,hS,hq⟩ := small_remainder T F he hl (half_pos hε) S₀
  let U := F S ⁻¹' Metric.ball z (ε/2)
  let W := {X | ‖T X‖ < ε/2}
  have hu : IsOpen U := Metric.isOpen_ball.preimage (hf S)
  have hw : MeasurableSet W := measurableSet_lt hT measurable_const
  have hp := finite_mask_positive S U hu Z (h₀ S hS)
  have hpn : commonGaussian 4 (mask (blocks S) ⁻¹' U ∩ remove S ⁻¹' W) ≠ 0 := by
    rw [remove,(mask_independent (blocks S)).measure_inter_preimage_eq_mul U W hu.measurableSet hw]
    exact mul_ne_zero hp hq
  intro h
  have hbad : ∀ᵐ X ∂commonGaussian 4, ¬ ‖T X - z‖ < ε := by
    rw [ae_iff]
    simpa only [not_not] using h
  apply hpn
  change commonGaussian 4 {X | X ∈ (mask (blocks S) ⁻¹' U ∩ remove S ⁻¹' W)} = 0
  have hn : ∀ᵐ X ∂commonGaussian 4, X ∉ (mask (blocks S) ⁻¹' U ∩ remove S ⁻¹' W) := by
    filter_upwards [regular_ae,hbad] with X hx hh
    rintro ⟨h₁,h₂⟩
    have h₃ : dist (F S (mask (blocks S) X)) z < ε/2 := h₁
    have h₄ : ‖T (remove S X)‖ < ε/2 := h₂
    rw [dist_eq_norm] at h₃
    apply hh
    rw [he S X hx,add_sub_right_comm]
    exact (norm_add_le ..).trans_lt (by linarith)
  rw [ae_iff] at hn
  simpa only [not_not] using hn

end UV.RelativeSoft.FlatPhoton