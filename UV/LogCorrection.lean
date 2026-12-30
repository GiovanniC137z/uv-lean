import UV.LogUpper
import UV.HeatLinkCollarDeterminant

/-! Next logarithmic term with a two-sided remainder for the exact spin product, with the zero mode, on an arbitrary fixed four-torus. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
open UV.HeatLinkDeterminant UV.HeatLinkMarks
namespace UV.LogProfile
local notation "V" => OSFourSpace
variable {a m δ σ R L κ r : ℝ}



theorem logarithmic_gain (b : NormalReciprocalBasis) (hm : 0<m) :
    ∀ᶠ σ in 𝓝[>] (0:ℝ),
      let L := depthLog m σ
      (2*cellVolume b)*σ^4/L^3*freeLog b m σ ∈
        Icc (π^2/6+((π^2/2)*log L-loss)/L) (π^2/6+((π^2/2)*log L+overhead)/L) := by
  filter_upwards [eventually_mesh b hm,self_mem_nhdsWithin] with σ h (hs : 0<σ)
  have hl : 0<depthLog m σ := by linarith [h.1]
  have hl' : 1≤depthLog m σ := by linarith [h.1]
  have hδ : 0<mesh m σ := by unfold mesh; positivity
  let y := sample b (mesh m σ)
  have hi : Integrable (fun x => profile (depthLog m σ) (‖y x‖^2)) := by
    apply (normal_packet_weight_integrable.const_mul ((24*exp 1+10)*3^6)).mono'
    · apply Measurable.aestronglyMeasurable
      have : Measurable y := sample_measurable _ _
      unfold profile
      fun_prop
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (profile_nonneg hl (sq_nonneg _))]
    exact profile_packet hl' _ _ ((h.2 x).trans (one_div_le_one_div_of_le zero_lt_one hl' |>.trans
      (by norm_num)))
  have H : (∫ x,profile (depthLog m σ) (‖y x‖^2)) ∈
      Icc (π^2/6+((π^2/2)*log (depthLog m σ)-loss)/(depthLog m σ))
        (π^2/6+((π^2/2)*log (depthLog m σ)+overhead)/(depthLog m σ)) :=
    ⟨lower_integral h.1 y hi h.2, upper_integral h.1 y hi h.2⟩
  rw [show y=sample b (mesh m σ) by rfl,cell_integral b hδ
    (fun x => profile (depthLog m σ) (‖x‖^2)) hi] at H
  simp only [rescaled_mode hm hs hl,tsum_div_const] at H
  dsimp only
  convert H using 1
  symm
  rw [show mesh m σ^4=(mesh m σ^2)^2 by ring,mesh,sq_sqrt (by positivity)]
  change _*cellVolume b*_ = _
  unfold freeLog
  field_simp

def leading (b : NormalReciprocalBasis) (κ : ℝ) := π^2/(12*cellVolume b*κ^2)
def costExtra (b : NormalReciprocalBasis) (κ : ℝ) := overhead/(2*cellVolume b*κ^2)
def costLoss (b : NormalReciprocalBasis) (κ : ℝ) := loss/(2*cellVolume b*κ^2)

theorem leading_pos (b : NormalReciprocalBasis) (hk : 0<κ) : 0 < leading b κ := by
  have := cellVolume_pos b
  unfold leading;positivity

theorem radial_gain (b : NormalReciprocalBasis) (hm : 0<m) (hk : 0<κ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ),
      let L := depthLog m (sqrt (κ*r))
      r^2*radialVacuumLog b m κ r ∈
        Icc (leading b κ*L^3+L^2*(3*leading b κ*log L-costLoss b κ))
          (leading b κ*L^3+L^2*(3*leading b κ*log L+costExtra b κ)) := by
  have ht : Tendsto (fun r => sqrt (κ*r)) (𝓝[>] 0) (𝓝[>] 0) := by
    have h0 : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (h0.const_mul κ).sqrt,?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr using sqrt_pos.mpr (mul_pos hk hr)
  filter_upwards [ht.eventually (logarithmic_gain b hm),
    (depthLog_tendsto hm |>.comp ht).eventually_gt_atTop 0,self_mem_nhdsWithin]
      with r h hl (hr : 0<r)
  have hp := cellVolume_pos b
  simp only [Function.comp_apply] at hl
  dsimp only at h
  rw [show sqrt (κ*r)^4=(sqrt (κ*r)^2)^2 by ring,sq_sqrt (by positivity)] at h
  dsimp only
  rw [radialVacuumLog_eq b hm hk hr]
  unfold leading costLoss costExtra
  rcases h with ⟨h1,h2⟩
  constructor
  · field_simp at h1 ⊢
    linarith only [h1]
  · field_simp at h2 ⊢
    linarith only [h2]

end UV.LogProfile
