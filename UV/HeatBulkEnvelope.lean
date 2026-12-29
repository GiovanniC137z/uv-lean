import UV.HeatBulkLattice

/-! A common integrable envelope for a four-dimensional massless covariance. The squared reciprocal singularity is locally integrable in dimension four. -/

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

def shell (q:V):=1/(1+‖q‖)^6
def guard (q:V):=shell q*(1+‖q‖⁻¹^2)
def smooth (q:V):=1/(1+‖q‖^2)^3

theorem shell_id (q:V):shell q=Grid.shell 6 q:=by
  unfold shell Grid.shell
  rw [rpow_neg (by positivity),←Real.rpow_natCast (1+‖q‖) 6,one_div]
  norm_num

theorem shell_int:Integrable shell:=by
  simp_rw [show shell=Grid.shell (N:=4) 6 from funext shell_id]
  exact integrable_one_add_norm (by simp;norm_num)

theorem guard_pos (q:V):0<guard q:=by unfold guard shell;positivity
theorem smooth_pos (q:V):0<smooth q:=by unfold smooth;positivity

theorem guard_int:Integrable guard:=by
  have a:Integrable (fun r:ℝ=>1/(1+‖r‖)^5):=by
    have h:=integrable_one_add_norm (E:=ℝ) (μ:=volume) (r:=5) (by simp)
    refine h.congr (ae_of_all _ fun r=>?_)
    change (1+‖r‖)^(-(5:ℝ))=1/(1+‖r‖)^5
    rw [rpow_neg (by positivity),←Real.rpow_natCast (1+‖r‖) 5,one_div]
    norm_num
  have b:Integrable (fun q:V=>shell q*‖q‖⁻¹^2):=by
    unfold shell
    rw [integrable_fun_norm_addHaar (E:=V) volume (f:=fun r:ℝ=>1/(1+r)^6*r⁻¹^2)]
    apply a.integrableOn.mono' (by apply Measurable.aestronglyMeasurable;fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t h
    have l:0<t:=h
    simp only [smul_eq_mul,finrank_euclideanSpace_fin,Real.norm_of_nonneg l.le]
    norm_num only [Nat.reduceSub]
    rw [Real.norm_of_nonneg (by positivity)]
    field_simp
    linarith
  exact (shell_int.add b).congr (ae_of_all _ fun q=>by simp [guard,mul_add])

theorem smooth_le (q:V):smooth q≤8*shell q:=by
  rw [smooth,shell,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have h:(1+‖q‖)^2≤2*(1+‖q‖^2):=by nlinarith [sq_nonneg (1-‖q‖)]
  nlinarith only [pow_le_pow_left₀ (by positivity) h 3]

end Lattice
end Volume
end UV.HeatBulk
