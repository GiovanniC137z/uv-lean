import UV.LogLift

/-! The correction has coefficient π²/2 in the scaled lower bound. Integrating the inverse-square loss costs only a fixed constant. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
open UV.HeatLinkDeterminant UV.HeatLinkMarks
namespace UV.LogProfile
local notation "V" => OSFourSpace
variable {a m δ σ R L κ r : ℝ}



def loss := 3*(π^2/2)+4*exp 2*(∫ x : V, photon 1 x)

theorem lower_integral (hL : 2≤L) (y : V → V)
    (hi : Integrable (fun x => profile L (‖y x‖^2)))
    (hy : ∀ x, ‖y x-x‖ ≤ 1/L) :
    π^2/6+((π^2/2)*log L-loss)/L ≤ ∫ x,profile L (‖y x‖^2) := by
  have hu : Integrable (fun x : V => max (1-‖x‖^2) 0) := by
    apply Integrable.of_integral_ne_zero
    rw [profile_integral_value]
    positivity
  have hw := (window_integrable 1).const_mul (log L-3)
  have hp := (continuum_soft_edge_budgets zero_lt_one).1.const_mul (4*exp 2)
  have hv : Integrable (fun x => ((log L-3)*window 1 x -4*exp 2*photon 1 x)/L) :=
    (hw.sub hp).div_const L
  have h : (∫ x : V, max (1-‖x‖^2) 0+((log L-3)*window 1 x -4*exp 2*photon 1 x)/L)
      ≤ ∫ x,profile L (‖y x‖^2) := by
    apply integral_mono_ae (hu.add hv) hi
    filter_upwards [show ∀ᵐ x : V ∂volume, x≠0 by simp [ae_iff]] with x hx
    exact lift_sample hL hx (hy _)
  rw [integral_add hu hv,profile_integral_value, integral_div,integral_sub hw hp,
    integral_const_mul,integral_const_mul,window_integral zero_le_one,one_pow] at h
  unfold loss
  convert h using 1
  ring

theorem eventually_mesh (b : NormalReciprocalBasis) (hm : 0<m) :
    ∀ᶠ σ in 𝓝[>] (0:ℝ), 2≤depthLog m σ ∧
    ∀ x, ‖sample b (mesh m σ) x-x‖ ≤ 1/depthLog m σ := by
  obtain ⟨B,_,hB⟩ := sample_displacement b
  have hsmall : Tendsto (fun σ : ℝ => σ^2*depthLog m σ) (𝓝[>] 0) (𝓝 0) := by
    have hz : Tendsto (fun σ : ℝ => σ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have h := ((hz.pow 2).mul_const (-log (2*m^2))).sub
      ((tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0:ℝ)<2)).const_mul 2)
    simp only [zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero,sub_zero] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with σ (hs : 0<σ)
    rw [depthLog,one_div,log_inv,log_mul (by positivity : 2*m^2 ≠ 0) (by positivity : σ^2 ≠ 0),log_pow]
    norm_num
    ring
  have h0 := hsmall.mul_const (2*B^2)
  rw [zero_mul] at h0
  filter_upwards [(depthLog_tendsto hm).eventually_ge_atTop 2,
    h0.eventually_le_const zero_lt_one,self_mem_nhdsWithin] with σ hl hb (hs : 0<σ)
  have hl' : 0<depthLog m σ := by linarith
  have hδ : 0<mesh m σ := by unfold mesh; positivity
  refine ⟨hl,fun x => (hB _ hδ x).trans ?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,div_pow,show mesh m σ^2=2*σ^2/depthLog m σ by rw [mesh,sq_sqrt (by positivity)]]
  field_simp
  linarith only [hb]

end UV.LogProfile
