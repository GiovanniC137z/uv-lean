import UV.PhotonLimitTransverse
import UV.RelativisticFlightTowerSum
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! An integrable three-dimensional majorant, including the infrared singularity of a massless photon. No frequency gap is used in the continuum. -/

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


def shell (q:Spatial):=1/(1+‖q‖)^4
def guard (q:Spatial):=shell q*(1+‖q‖⁻¹)
def smooth (q:Spatial):=1/(1+‖q‖^2)^3

theorem shell_id (q:Spatial):shell q=Grid.shell 4 q:=by
  unfold shell Grid.shell
  rw [rpow_neg (by positivity),←Real.rpow_natCast (1+‖q‖) 4,one_div]
  norm_num

theorem shell_int:Integrable shell:=by
  simp_rw [show shell=Grid.shell (N:=3) 4 from funext shell_id]
  exact integrable_one_add_norm (by simp;norm_num)

theorem guard_pos (q:Spatial):0<guard q:=by unfold guard shell;positivity
theorem smooth_pos (q:Spatial):0<smooth q:=by unfold smooth;positivity

theorem guard_int:Integrable guard:=by
  have a:Integrable (fun r:ℝ=>1/(1+‖r‖)^3):=by
    have h:=integrable_one_add_norm (E:=ℝ) (μ:=volume) (r:=3) (by simp)
    refine h.congr (ae_of_all _ fun r=>?_)
    change (1+‖r‖)^(-(3:ℝ))=1/(1+‖r‖)^3
    rw [rpow_neg (by positivity),←Real.rpow_natCast (1+‖r‖) 3,one_div]
    norm_num
  have b:Integrable (fun q:Spatial=>shell q*‖q‖⁻¹):=by
    unfold shell
    rw [integrable_fun_norm_addHaar (E:=Spatial) volume (f:=fun r:ℝ=>1/(1+r)^4*r⁻¹)]
    apply a.integrableOn.mono' (by apply Measurable.aestronglyMeasurable;fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t h
    have l:0<t:=h
    simp only [smul_eq_mul,finrank_euclideanSpace_fin,Real.norm_of_nonneg l.le]
    norm_num only [Nat.reduceSub]
    rw [Real.norm_of_nonneg (by positivity)]
    field_simp
    linarith
  exact (shell_int.add b).congr (ae_of_all _ fun q=>by simp [guard,mul_add])

theorem smooth_le (q:Spatial):smooth q≤4*shell q:=by
  rw [smooth,shell,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have h: (1+‖q‖)^2≤2*(1+‖q‖^2):=by nlinarith [sq_nonneg (1-‖q‖)]
  have g: (1+‖q‖)^4≤4*(1+‖q‖^2)^2:=by nlinarith [pow_le_pow_left₀ (by positivity) h 2]
  nlinarith [pow_le_pow_right₀ (by nlinarith : 1≤1+‖q‖^2) (by decide : 2≤3)]

end Mesh
end Cell
end UV.PhotonLimit
