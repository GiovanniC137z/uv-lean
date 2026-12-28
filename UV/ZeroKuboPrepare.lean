import UV.ZeroKuboPeriod
import UV.HeatLinkMaxwellCovariance
import UV.ZeroKuboTranslate

/-! The finite harmonic readout is a smooth periodic connection on the original sector plane. The preparation uses the transverse orthogonal projection and the fixed positive readout depth. -/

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
variable {R : ℝ} (hr : 0<R) {I : Type} [Fintype I]
    (k : I → MeanZeroMode) (Z : I → V)
theorem wave_smooth (R : ℝ) : ContDiff ℝ ∞ (wave R k Z) := by
  apply ContDiff.sum
  intro i _
  have hs : ContDiff ℝ ∞ (shape R (k i)) := by
    unfold shape chart
    simp only [realTorusMode_cover_eq]
    exact (modeOnCover_contDiff (k i) ∞).comp (contDiff_const.smul contDiff_id)
  exact hs.smul contDiff_const

def waves : Connection (frame hr) where
  A := wave R k Z
  ha := (wave_smooth k Z R).continuous
  M := ∑ i, ‖realTorusMode (k i)‖*‖Z i‖
  hm := Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  hb x := by
    apply (norm_sum_le ..).trans
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (shape_bound ..) (norm_nonneg _)
  smooth := wave_smooth k Z R
  periodic w x := by simp only [wave,shape_period hr]

def normalize (hr : 0<R) := R / √(vol hr)
theorem normalizing : vol hr*normalize hr^2=R^2 := by
  rw [normalize,div_pow,Real.sq_sqrt (vol_pos hr).le]
  have hv := vol_pos hr
  field_simp

abbrev Slots (I : Type) := I × Fin 2 × Fin 4
def input (X : Slots I → ℝ) (i : I) : V :=
  WithLp.toLp 2 (fun j => X (i,0,j))
def transverse (k : MeanZeroMode) := (ℝ ∙ phaseVector k)ᗮ.starProjection
def screen (a R : ℝ) (k : MeanZeroMode) := exp (-(a/R)*latticeFrequency k)
def loadMode (hr : 0<R) (a : ℝ) (k : MeanZeroMode) (x : V) :=
  (normalize hr * screen a R k / latticeFrequency k) • transverse k x
def feeds (hr : 0<R) (a : ℝ) (k : I → MeanZeroMode) (X : Slots I → ℝ) :=
  fun i => loadMode hr a (k i) (input X i)
def finiteField (hr : 0<R) (a : ℝ) (k : I → MeanZeroMode) (X : Slots I → ℝ) :=
  waves hr k (feeds hr a k X)

end UV.SlabPhoton.Harmonics
