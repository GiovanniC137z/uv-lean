import UV.PhotonLimitWindowCovariance

/-! A positive spectral fraction rules out faster exponential decay at each suitable soft momentum. The prefactor and the onset of the supposed bound can depend on the mode. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.PhotonBand.Window

set_option maxHeartbeats 1500000

open UV.PhotonBand

open UV.PhotonLimit.Spectral Real

theorem slow {k δ B : ℝ} {F : ℝ → ℝ} (M : Mode F k δ)
    (hB : k < B * √(ratio δ)) (A : ℝ) :
    ∀ᶠ t : ℝ in atTop, A*exp (-B*t) < F t := by
  let s := k/√(ratio δ)
  have hr := sqrt_pos.mpr (ratio_pos M.nn M.small)
  have hs : 0 < B-s := sub_pos.mpr ((div_lt_iff₀ hr).mpr hB)
  have ht : Tendsto (fun t => A * exp (-((B-s)*t))) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hs)).const_mul A
  have hp := M.pos
  have hf := floor_pos M.nn
  have h0 : 0 < √(ratio δ)*floorMass δ/(2*k) := by positivity
  filter_upwards [ht.eventually (gt_mem_nhds h0),eventually_ge_atTop 0] with t h hu
  apply lt_of_lt_of_le _ (covariance M hu).1
  rw [show -B*t = -s*t + -((B-s)*t) by ring,exp_add,mul_left_comm]
  exact mul_lt_mul_of_pos_left h (exp_pos _)

end UV.PhotonBand.Window
