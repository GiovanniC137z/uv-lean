import UV.ZeroKuboPeriod
import UV.HeatLinkMaxwellCovariance
import UV.ZeroKuboCouple
import UV.ZeroKuboLinear

/-! Uniform convergence of the actual filtered fields almost surely. Taking the determinant uses all spatial modes and the entire smooth charge dependence. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Harmonics

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Real UV.SlabPhoton.Periodic
open scoped RealInnerProductSpace ContDiff


local instance : Fact (0<(2:ℝ)*π) := ⟨by positivity⟩
variable {R a : ℝ} (hr : 0<R) (ha : 0<a) (X : Sample)

include hr ha in
theorem partial_limit (i : Fin 4) :
    Tendsto (finiteReadout a R X i) atTop (𝓝 (seriesComponent a R X i)) :=
  (term_summable (div_pos ha hr) (osAxis i) X).of_norm.hasSum

theorem physical_limit (hX : X∈regularSet) :
    UniformField (fun s => truncated hr a s X) atTop (realField hr ha X) := by
  let f (s : Finset MeanZeroMode) (i : Fin 4) :=
    |normalize hr| * ‖finiteReadout a R X i s-seriesComponent a R X i‖
  have h (i : Fin 4) : Tendsto (fun s => f s i) atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero,mul_zero] using
      ((partial_limit hr ha X i).sub (tendsto_const_nhds (x:=seriesComponent a R X i))).norm.const_mul
        |normalize hr|
  have hs : Tendsto (fun s => ∑ i,f s i) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finset_sum Finset.univ (fun i _ => h i)
  intro c hc
  filter_upwards [hs.eventually (gt_mem_nhds hc)] with s hs'
  intro x
  apply le_trans _ hs'.le
  apply le_of_sq_le_sq _ (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (norm_nonneg _))
  rw [EuclideanSpace.norm_sq_eq]
  apply le_trans _ (Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ =>
    mul_nonneg (abs_nonneg _) (norm_nonneg _)))
  apply Finset.sum_le_sum
  intro i _
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [PiLp.sub_apply,finite_read hr a X s hX]
  change ‖_ - actual hr a X x i‖≤_
  rw [actual_read,←mul_sub,norm_mul,Real.norm_eq_abs (normalize hr)]
  exact mul_le_mul_of_nonneg_left
    ((finiteReadout a R X i s-seriesComponent a R X i).norm_coe_le_norm _) (abs_nonneg _)

def exactWeight (hr : 0<R) (ha : 0<a) (e m : ℝ) (X : Sample) :=
  weightAt ha e m (realField hr ha X)
def projectedWeight (hr : 0<R) (ha : 0<a) (e m : ℝ) (s : Finset MeanZeroMode) (X : Sample) :=
  weightAt ha e m (truncated hr a s X)

theorem projected_limit (hR : 1≤R) (e m : ℝ) :
    ∀ᵐ X ∂commonGaussian 4,
      Tendsto (fun s => projectedWeight hr ha e m s X) atTop (𝓝 (exactWeight hr ha e m X)) :=
  regular_ae.mono fun X hX =>
    Periodic.weight_limit (period_gap hr hR) ha e m (physical_limit hr ha X hX)

end UV.SlabPhoton.Harmonics
