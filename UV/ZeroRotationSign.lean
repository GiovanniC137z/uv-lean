import UV.ZeroRotationThermal
import UV.ZeroGridResponse
import UV.ContinueWilsonCurrentRotation

/-! At small transfer the true heat response is strictly negative in every direction perpendicular to the chosen unit probe. A cubic quadrature error is enough for the very first mode. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMarks.Soft
open UV.MarkedRay UV.RelativeSoft UV.FurtherCurvatureShell UV.HeatLinkMarks.HeatSewing
open scoped Classical Topology Matrix.Norms.L2Operator RealInnerProductSpace
namespace UV.HeatRotation

set_option maxHeartbeats 1600000

open UV.HeatMaxwell UV.ThermalTrace UV.ChargedGrid

local instance instSignW : MeasurableSpace EuclideanPlaneMomentum := borel _
local instance instSignWB : BorelSpace EuclideanPlaneMomentum := ⟨rfl⟩

variable {a m : ℝ} (ha : 0<a) (hm : 0<m)
include ha hm

theorem radial_response (p : K) (hp : p≠0) (ht : ⟪p,(lockedUnit softTransverse).val⟫=0) :
    (∫ k, thermalResponse m a softTransverse p k) =
      -4*∫ k,heatWidthNativeResponse m a k ‖p‖ := by
  let v : UnitVector K := ⟨‖p‖⁻¹ • p,by
    rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp)]⟩
  let u := lockedUnit softTransverse
  have h0 : ⟪(osAxis 1).val,u.val⟫=0 := by
    rw [show u = osAxis 2 from locked_axis heatSectorCoordinates_transverse]
    simp [osAxis,EuclideanSpace.inner_single_left]
  have h1 : ⟪v.val,u.val⟫=0 := by
    change ⟪‖p‖⁻¹ • p,(lockedUnit softTransverse).val⟫=0
    rw [real_inner_smul_left,ht,mul_zero]
  obtain ⟨L,H,H'⟩ := wilson_orthogonal_unit_pair _ _ _ _ h0 h1
  have hh : L u.val = u.val := congrArg Subtype.val H'
  have he : L (‖p‖ • (osAxis 1).val) = p := by
    rw [map_smul,show L (osAxis 1).val=v.val from congrArg Subtype.val H]
    exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hp) p
  rw [←thermal_integral hm ha,
    show heatSectorCoordinates (‖p‖ • softLongitudinal.val) = ‖p‖ • (osAxis 1).val from locked_ray ‖p‖,
    ← L.measurePreserving.integral_comp L.toHomeomorph.measurableEmbedding
      (thermalResponse m a softTransverse p)]
  apply integral_congr_ae
  exact ae_of_all _ fun k => by
    simpa only [he] using move_response ha hm hh (‖p‖ • (osAxis 1).val) k

theorem strict_deficit :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ t : ℝ in 𝓝[≠] 0,
      c*t^2 < 4 * (∫ k, heatWidthNativeResponse m a k t) := by
  obtain ⟨h,hc⟩ := heat_width_divided_limit hm ha (readout:=fun _ => 1) tendsto_const_nhds
  let b := heatTransverseSoftCoefficient m a
  have hb : 0<b := hc
  refine ⟨b/2*(2*π)^4,by positivity,?_⟩
  filter_upwards [h.eventually_const_lt (half_lt_self hb),self_mem_nhdsWithin] with t ht hn
  change t≠0 at hn
  rw [mul_one,lt_div_iff₀ (sq_pos_of_ne_zero hn)] at ht
  have hh := mul_lt_mul_of_pos_right ht (show 0<(2*π)^4 by positivity)
  rw [show ∀ A : ℝ,4/(2*π)^4*A*(2*π)^4=4*A by intro A;field_simp] at hh
  rw [mul_right_comm (b/2)]
  exact hh

end UV.HeatRotation