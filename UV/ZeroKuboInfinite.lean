import UV.ZeroKuboPeriod
import UV.HeatLinkMaxwellCovariance
import UV.ZeroKuboStandard

/-! The uncut connection is the smooth harmonic lift from the common Maxwell sample, pulled back to the physical chart at the original positive depth. -/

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
def actual (hr : 0<R) (a : ℝ) (X : Sample) :=
  fun x : V => field (normalize hr) (a/R) X (R⁻¹ • x)
def seriesComponent (a R : ℝ) (X : Sample) (i : Fin 4) :=
  UV.HeatLinkMaxwell.component (a/R) (osAxis i) X

theorem actual_read (a : ℝ) (x : V) (i : Fin 4) :
    actual hr a X x i = normalize hr * seriesComponent a R X i (chart R x) := rfl

include ha in
theorem actual_smooth : ContDiff ℝ ∞ (actual hr a X) :=
  (field_smooth _ (div_pos ha hr) X).comp (contDiff_const.smul contDiff_id)

def realField (hr : 0<R) (ha : 0<a) (X : Sample) : Connection (frame hr) where
  A := actual hr a X
  ha := (actual_smooth hr ha X).continuous
  M := ∑ i, |normalize hr| * ‖seriesComponent a R X i‖
  hm := Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (norm_nonneg _)
  hb x := by
    apply le_of_sq_le_sq _ (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (norm_nonneg _))
    rw [EuclideanSpace.norm_sq_eq]
    apply le_trans _ (Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ =>
      mul_nonneg (abs_nonneg _) (norm_nonneg _)))
    apply Finset.sum_le_sum
    intro i _
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [actual_read,norm_mul,Real.norm_eq_abs (normalize hr)]
    exact mul_le_mul_of_nonneg_left ((seriesComponent a R X i).norm_coe_le_norm _) (abs_nonneg _)
  smooth := actual_smooth hr ha X
  periodic w x := by ext i;rw [actual_read,actual_read,chart_period hr]

theorem actual_zero (a : ℝ) (ha : 0<a) (i : Fin 4) :
    (∫ x,actual hr a X x i ∂cellVolume (frame hr))=0 := by
  simp_rw [actual_read]
  rw [integral_const_mul,cell_haar hr (seriesComponent a R X i),
    seriesComponent,component_mean_zero (div_pos ha hr),mul_zero,mul_zero]

end UV.SlabPhoton.Harmonics
