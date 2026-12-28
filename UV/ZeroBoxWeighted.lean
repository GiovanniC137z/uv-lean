import UV.ZeroBoxTiling
import UV.ContinueOrderedCurrentRootWords

/-! Uniform weighted sampling of spatial Schwartz jets by comparison with the same function on the translated cells. There is no constraint on the size of the translation. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

open scoped SchwartzMap Matrix.Norms.L2Operator
variable {Q ι : Type*} [MeasurableSpace Q] [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ
attribute [local instance] rootedSlotMeasurable rootedSlotBorel

open private sample_integrable from UV.ContinueTwoBandGradedSchwartz

theorem far_power {x y : Spatial} (h : ‖x-y‖≤3) :
    gradedSamplingWeight x ≤ 4^5 * gradedSamplingWeight y := by
  have ht : 1+‖y‖≤4*(1+‖x‖) := by
    rw [norm_sub_rev] at h
    linarith [norm_sub_norm_le y x,norm_nonneg x]
  unfold gradedSamplingWeight
  rw [←div_eq_mul_inv,le_div_iff₀ (by positivity),inv_mul_eq_div,
    div_le_iff₀ (by positivity),←mul_pow]
  exact pow_le_pow_left₀ (by positivity) ht _

theorem shifted_jet (f : 𝓢(Spatial,Mat)) (n : ℕ) :
    ∃ A : ℝ,0≤A ∧ ∀ d : ℝ,0<d → d≤1 → ∀ s : Spatial,
      Integrable (fun p => ‖iteratedFDeriv ℝ n f (floorAt d p+s)‖) ∧
      (∫ p,‖iteratedFDeriv ℝ n f (floorAt d p+s)‖)≤A := by
  let K : ℝ := 2^5*(Finset.Iic (5,n)).sup (fun m : ℕ × ℕ =>
    SchwartzMap.seminorm ℝ m.1 m.2) f
  have hD (x : Spatial) : (1+‖x‖)^5*‖iteratedFDeriv ℝ n f x‖ ≤ K :=
    SchwartzMap.one_add_le_sup_seminorm_apply (𝕜:=ℝ) (m:=(5,n)) (le_refl 5) (le_refl n) f x
  have hK : 0 ≤ K := (mul_nonneg (by positivity) (norm_nonneg _)).trans (hD 0)
  have hw : 0 ≤ ∫ p,gradedSamplingWeight p :=
    integral_nonneg fun _ => by unfold gradedSamplingWeight;positivity
  refine ⟨K*(4^5*(∫ p,gradedSamplingWeight p)),by positivity,fun d hd hd' s => ?_⟩
  have hi := ((sample_integrable.comp_add_right s).const_mul ((4:ℝ)^5)).const_mul K
  have hx (p) : ‖iteratedFDeriv ℝ n f (floorAt d p+s)‖ ≤ K*(4^5*gradedSamplingWeight (p+s)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (far_power
      (x:=floorAt d p+s) (by rw [add_sub_add_right_eq_sub];linarith [floor_shift hd p])) hK)
    unfold gradedSamplingWeight
    rw [←div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
    exact hD _
  have hm := (show Continuous (iteratedFDeriv ℝ n f) from
    (f.smooth (n:ℕ∞)).continuous_iteratedFDeriv').norm.measurable.comp
    ((floor_meas d).add_const s)
  have ht := hi.mono' hm.aestronglyMeasurable
    (ae_of_all _ fun p => by simp only [Function.comp_apply,Real.norm_eq_abs,abs_norm]; exact hx p)
  refine ⟨ht,(integral_mono ht hi hx).trans_eq ?_⟩
  simp only [integral_const_mul,integral_add_right_eq_self gradedSamplingWeight]

end UV.BoxLimit