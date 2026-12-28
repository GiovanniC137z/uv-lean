import UV.ZeroKuboRemove
import UV.ZeroKuboIsonormal

/-! Continuity of the connected covariance in the free L² norm for bounded weights. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton

set_option maxHeartbeats 1500000

open scoped RealInnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Ω → ℝ} {C : ℝ} (hw : AEStronglyMeasurable W μ)
    (hb : ∀ᵐ x ∂μ, ‖W x‖≤C)

omit [IsProbabilityMeasure μ] in
theorem variance_ae (W : Ω → ℝ) {Y Z : Ω → ℝ} (h : Y=ᵐ[μ] Z) :
    variance μ W Y=variance μ W Z := by
  have he (j : ℕ) : testMoment μ W Y j=testMoment μ W Z j :=
    integral_congr_ae (h.mono fun _ hh => by simp only [hh])
  simp only [variance,he]

include hw hb
omit [IsProbabilityMeasure μ] in
theorem multiply_lp (Y : Lp ℝ 2 μ) : MemLp (fun x => W x*Y x) 2 μ := by
  apply MemLp.of_le_mul (c:=C) (Lp.memLp Y) (hw.mul (Lp.aestronglyMeasurable _))
  exact hb.mono fun x hx => (norm_mul ..).le.trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

def multiply (Y : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  (multiply_lp hw hb Y).toLp (fun x => W x*Y x)

omit [IsProbabilityMeasure μ] in
theorem multiply_ae (Y : Lp ℝ 2 μ) :
    (multiply hw hb Y : Ω → ℝ) =ᵐ[μ] (fun x => W x*Y x) :=
  (multiply_lp hw hb Y).coeFn_toLp

omit [IsProbabilityMeasure μ] in
theorem multiply_cont : Continuous (multiply hw hb) := by
  refine (LipschitzWith.of_dist_le_mul (K:=⟨max C 0,le_max_right _ _⟩) (f:=multiply hw hb) ?_).continuous
  intro X Y
  rw [dist_eq_norm,dist_eq_norm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hb,multiply_ae hw hb X,multiply_ae hw hb Y,
    Lp.coeFn_sub (multiply hw hb X) (multiply hw hb Y),Lp.coeFn_sub X Y] with x h h₁ h₂ h₃ h₄
  rw [h₃,h₄,Pi.sub_apply,Pi.sub_apply,h₁,h₂,←mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_right (h.trans (le_max_left _ _)) (norm_nonneg _)

theorem variance_cont : Continuous (fun Y : Lp ℝ 2 μ => variance μ W Y) := by
  let U := (MemLp.of_bound (p:=2) hw C hb).toLp W
  have he (Y : Lp ℝ 2 μ) :
      variance μ W Y = ⟪Y,multiply hw hb Y⟫/(∫ x,W x ∂μ) -
        (⟪Y,U⟫/(∫ x,W x ∂μ))^2 := by
    have h₁ : testMoment μ W Y 1=⟪Y,U⟫ := by
      rw [L2.inner_def,testMoment]
      apply integral_congr_ae
      filter_upwards [(MemLp.of_bound (p:=2) hw C hb).coeFn_toLp] with x h
      simp [U,h,RCLike.inner_apply,mul_comm]
    have h₂ : testMoment μ W Y 2=⟪Y,multiply hw hb Y⟫ := by
      rw [L2.inner_def,testMoment]
      apply integral_congr_ae
      filter_upwards [multiply_ae hw hb Y] with x h
      simp [h,RCLike.inner_apply]
      ring
    rw [variance,h₁,h₂,test_at_zero]
  simp_rw [he]
  exact ((continuous_id.inner (𝕜:=ℝ) (multiply_cont hw hb)).div_const _).sub
    (((continuous_id.inner (𝕜:=ℝ) continuous_const).div_const _).pow 2)

end UV.SlabPhoton
