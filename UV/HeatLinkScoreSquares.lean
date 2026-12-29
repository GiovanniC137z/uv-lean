import UV.PhotonLimitMovingTest
import UV.ZeroKuboTiltedTest

/-! Weighted second moments converge when both the bounded density and the free Gaussian test vary. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.HeatBulk.Score

set_option maxHeartbeats 1300000

open UV.SlabPhoton
open UV.PhotonLimit
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {K : ℝ} {W : Ω → ℝ} (g : AEStronglyMeasurable W μ)
  (b : ∀ᵐ x ∂μ, ‖W x‖ ≤ K)

include g b
theorem as_inner (x : Lp ℝ 2 μ) :
    testMoment μ W x 2 = ⟪x,multiply g b x⟫ := by
  rw [testMoment,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [multiply_ae g b x] with a h
  rw [h,RCLike.inner_apply]
  simp only [conj_trivial]
  ring

theorem weighted_norm (x : Lp ℝ 2 μ) :
    ‖multiply g b x‖ ≤ max K 0 * ‖x‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [b,multiply_ae g b x] with a h j
  rw [j,norm_mul]
  exact mul_le_mul_of_nonneg_right (h.trans (le_max_left ..)) (norm_nonneg _)

theorem exchange (x y : Lp ℝ 2 μ) : ⟪x,multiply g b y⟫ = ⟪y,multiply g b x⟫ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [multiply_ae g b x,multiply_ae g b y] with a h j
  simp only [h,j,RCLike.inner_apply,conj_trivial]
  ring

theorem gap (x y : Lp ℝ 2 μ) :
    ‖testMoment μ W x 2 - testMoment μ W y 2‖ ≤
      ‖x-y‖ * (max K 0 * ‖x‖) + ‖x-y‖ * (max K 0 * ‖y‖) := by
  have u (z : Lp ℝ 2 μ) := (norm_inner_le_norm (𝕜:=ℝ) (x-y) (multiply g b z)).trans
    (mul_le_mul_of_nonneg_left (weighted_norm g b z) (norm_nonneg _))
  rw [as_inner g b,as_inner g b,show ⟪x,multiply g b x⟫ - ⟪y,multiply g b y⟫ =
    ⟪x-y,multiply g b x⟫ + ⟪x-y,multiply g b y⟫ by
      rw [inner_sub_left,inner_sub_left,exchange g b y x];ring]
  exact (norm_add_le ..).trans (add_le_add (u x) (u y))

omit g b

theorem second_limit {I : Type} {l : Filter I} [l.IsCountablyGenerated]
    {F : I → Ω → ℝ} {w : Ω → ℝ}
    (m : ∀ i,AEStronglyMeasurable (F i) μ) (h : ∀ i,∀ᵐ a ∂μ,‖F i a‖ ≤ K)
    (t : ∀ᵐ a ∂μ,Tendsto (fun i => F i a) l (𝓝 (w a)))
    {u : I → Lp ℝ 2 μ} {x : Lp ℝ 2 μ} (v : Tendsto u l (𝓝 x)) :
    Tendsto (fun i => testMoment μ (F i) (u i) 2) l (𝓝 (testMoment μ w x 2)) := by
  have r := tested_limit m h t ((memLp_two_iff_integrable_sq (Lp.memLp x).1).mp (Lp.memLp x))
  have z : Tendsto (fun i => ‖u i-x‖) l (𝓝 0) := by
    simpa using (v.sub_const x).norm
  have p : Tendsto (fun i => testMoment μ (F i) (u i) 2 - testMoment μ (F i) x 2) l (𝓝 0) := by
    apply squeeze_zero_norm (fun i => gap (m i) (h i) (u i) x)
    simpa using (z.mul (v.norm.const_mul (max K 0))).add (z.mul_const (max K 0 * ‖x‖))
  simpa only [testMoment,sub_add_cancel,zero_add] using p.add r


end UV.HeatBulk.Score
