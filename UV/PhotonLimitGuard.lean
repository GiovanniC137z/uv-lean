import UV.PhotonLimitLattice

/-! Uniform control through the cells closest to zero. In particular the constant does not depend on the smallest positive lattice frequency. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
open Join Comparison
namespace Cell
open UV.OpticalMoment.Model.Tower
namespace Mesh


theorem no_zero:∀ᵐ q:Spatial ∂volume,q≠0:=by simp [ae_iff]

theorem guarded {R:ℝ} (h:1≤R) {q:Spatial} (u:q≠0):
    guard (snap R q)≤1024*guard q:=by
  have hr:0<R:=by linarith
  have w:‖q-snap R q‖≤3:=by
    apply (nearby hr q).trans
    rw [←mul_div_assoc,div_le_iff₀ hr];linarith
  have a:shell (snap R q)≤256*shell q:=by
    rw [shell_id,shell_id]
    have l:=Grid.compare (by norm_num:0≤(4:ℝ)) w
    rw [show ((1:ℝ)+3)^(4:ℝ)=256 by norm_num] at l
    exact l
  have d:1+‖snap R q‖⁻¹≤4*(1+‖q‖⁻¹):=by
    by_cases e:snap R q=0
    · rw [e,norm_zero,inv_zero]
      linarith [show (0:ℝ)≤‖q‖⁻¹ by positivity]
    have b:‖snap R q‖⁻¹≤4*‖q‖⁻¹:=by
      have x:=norm_pos_iff.mpr e
      have y:=norm_pos_iff.mpr u
      rw [←div_eq_mul_inv,inv_eq_one_div,div_le_div_iff₀ x y,one_mul]
      exact bounded_gap hr q e
    linarith
  rw [guard,guard]
  refine (mul_le_mul a d (by positivity) (by unfold shell;positivity)).trans_eq ?_
  ring

theorem smooth_small (q:Spatial):smooth q≤1:=by
  unfold smooth
  have b:1≤(1+‖q‖^2)^3:=one_le_pow₀ (by nlinarith)
  exact (div_le_one (by positivity)).mpr b

theorem smooth_guard (q:Spatial):smooth q^2*‖q‖⁻¹≤4*guard q:=by
  have h:0≤shell q:=by unfold shell;positivity
  have b:smooth q^2≤4*shell q:=(by rw [sq];exact mul_le_of_le_one_right (smooth_pos q).le (smooth_small q) : smooth q^2≤smooth q).trans (smooth_le q)
  rw [guard,←mul_assoc]
  exact mul_le_mul b (le_add_of_nonneg_left zero_le_one) (by positivity) (by positivity)

end Mesh
end Cell
end UV.PhotonLimit
