import UV.ZeroKuboPeriod
import UV.HeatLinkMaxwellCovariance
import UV.ZeroKuboFull

/-! Physical momentum, zero mean and unnormalized torus L² metric. Each scalar mode has norm one. The readout is exactly exp(−a|p|) times the same unsampled transverse boundary coefficient. -/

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
open private frequency_ge_one from UV.HeatLinkMaxwellModes
variable {R a : ℝ} (hr : 0<R) (ha : 0<a) (k : MeanZeroMode)
def momentum (R : ℝ) (k : MeanZeroMode) := R⁻¹ • phaseVector k
def mode (hr : 0<R) (k : MeanZeroMode) (x : V) := (√(vol hr))⁻¹*shape R k x
def boundary (R : ℝ) (k : MeanZeroMode) (X : Sample) := R • boundaryVector k X

include hr in
theorem momentum_norm : ‖momentum R k‖=latticeFrequency k/R := by
  rw [momentum,norm_smul,Real.norm_eq_abs,frequency_norm,abs_inv,abs_of_pos hr,div_eq_inv_mul]
include hr in
theorem momentum_gap : 1/R ≤ ‖momentum R k‖ := by
  rw [momentum_norm hr]
  exact div_le_div_of_nonneg_right (frequency_ge_one k) hr.le

theorem boundary_transverse (R : ℝ) (X : Sample) :
    ⟪momentum R k,boundary R k X⟫=0 := by
  rw [momentum,boundary,real_inner_smul_left,real_inner_smul_right,transverse_mode,mul_zero,mul_zero]

theorem mode_normalized (l : MeanZeroMode) :
    (∫ x,mode hr k x*mode hr l x ∂cellVolume (frame hr)) = if k=l then 1 else 0 := by
  have h (x) : mode hr k x*mode hr l x=(vol hr)⁻¹*(shape R k x*shape R l x) := by
    rw [mode,mode,mul_mul_mul_comm,←sq,inv_pow,Real.sq_sqrt (vol_pos hr).le]
  simp_rw [h]
  rw [integral_const_mul,shape_sq,inv_mul_cancel_left₀ (vol_pos hr).ne']

theorem sampled_mode (X : Sample) (hX : X∈regularSet) (i : Fin 4) :
    (∫ x,(realField hr ha X).A x i*mode hr k x ∂cellVolume (frame hr)) =
      exp (-a*‖momentum R k‖) * boundary R k X i := by
  let g : ContinuousField := seriesComponent a R X i * realTorusMode k
  have hg : (∫ Y,g Y ∂normalizedTorusVolume) =
      screen a R k * boundaryVector k X i := by
    change fourierHaarReadout k (UV.HeatLinkMaxwell.component (a/R) (osAxis i) X) = _
    rw [component_mode (div_pos ha hr),readCoefficient,polarization_mode,axis_read]
    simp only [UV.HeatLinkMaxwell.sample,if_pos hX,screen]
  have hh (x) : (realField hr ha X).A x i*mode hr k x =
      (normalize hr*(√(vol hr))⁻¹) * g (chart R x) := by
    change actual hr a X x i * mode hr k x=_
    rw [mode,actual_read,shape,mul_mul_mul_comm]
    rfl
  have hv := vol_pos hr
  have hq : (normalize hr*(√(vol hr))⁻¹)*vol hr=R := by
    rw [normalize,div_eq_mul_inv,mul_assoc R,←sq,inv_pow,Real.sq_sqrt hv.le]
    field_simp
  simp_rw [hh]
  rw [integral_const_mul,cell_haar hr g,hg,← mul_assoc,hq,boundary,PiLp.smul_apply,
    smul_eq_mul,momentum_norm hr,screen,show -(a/R)*latticeFrequency k =
      -a*(latticeFrequency k/R) by ring]
  ring

end UV.SlabPhoton.Harmonics
