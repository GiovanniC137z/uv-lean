import UV.HeatBulkEnvelope

/-! Uniform integrable majorant for every reciprocal mesh, including all boxes adjacent to the zero mode. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Periodic Harmonics Source
open scoped ContDiff
namespace Volume
open UV.OpticalMoment.Model.Tower
namespace Lattice

theorem no_zero:∀ᵐ q:V ∂volume,q≠0:=by simp [ae_iff]

theorem guarded {R:ℝ} (h:1≤R) {q:V} (u:q≠0):
    guard (snap R q)≤390625*guard q:=by
  have hr:0<R:=by linarith
  have w:‖q-snap R q‖≤4:=by
    apply (nearby hr q).trans
    rw [←mul_div_assoc,div_le_iff₀ hr];linarith
  have a:shell (snap R q)≤15625*shell q:=by
    rw [shell_id,shell_id]
    have l:=Grid.compare (by norm_num:0≤(6:ℝ)) w
    rw [show ((1:ℝ)+4)^(6:ℝ)=15625 by norm_num] at l
    exact l
  have d:1+‖snap R q‖⁻¹^2≤25*(1+‖q‖⁻¹^2):=by
    by_cases e:snap R q=0
    · rw [e,norm_zero,inv_zero]
      nlinarith [sq_nonneg ‖q‖⁻¹]
    have b:‖snap R q‖⁻¹≤5*‖q‖⁻¹:=by
      have x:=norm_pos_iff.mpr e
      have y:=norm_pos_iff.mpr u
      rw [←div_eq_mul_inv,inv_eq_one_div,div_le_div_iff₀ x y,one_mul]
      exact bounded_gap hr q e
    nlinarith only [pow_le_pow_left₀ (by positivity) b 2]
  rw [guard,guard]
  refine (mul_le_mul a d (by positivity) (by unfold shell;positivity)).trans_eq ?_
  ring

theorem smooth_small (q:V):smooth q≤1:=by
  unfold smooth
  have b:1≤(1+‖q‖^2)^3:=one_le_pow₀ (by nlinarith)
  exact (div_le_one (by positivity)).mpr b

theorem smooth_guard (q:V):smooth q^2*‖q‖⁻¹^2≤8*guard q:=by
  have h:0≤shell q:=by unfold shell;positivity
  have b:smooth q^2≤8*shell q:=(by rw [sq];exact mul_le_of_le_one_right (smooth_pos q).le (smooth_small q) : smooth q^2≤smooth q).trans (smooth_le q)
  rw [guard,←mul_assoc]
  exact mul_le_mul b (le_add_of_nonneg_left zero_le_one) (by positivity) (by positivity)

end Lattice
end Volume
end UV.HeatBulk
