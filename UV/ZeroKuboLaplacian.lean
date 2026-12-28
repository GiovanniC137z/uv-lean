import UV.ZeroKuboPeriod
import UV.HeatLinkMaxwellCovariance
import UV.ZeroKuboPhysicalModes

/-! The Fourier multiplier in inverseMaxwell is computed from the physical negative Laplacian on each normalized real mode, using the four unit coordinate axes. -/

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


variable {R : ℝ} (hr : 0<R) (k : MeanZeroMode) (x : V) (j : Fin 4)
def along (x : V) (j : Fin 4) (t : ℝ) := x+t • (osAxis j).val
def axisSlope (f : V → ℝ) (j : Fin 4) (x : V) := deriv (fun t => f (along x j t)) 0
def negativeLaplacian (f : V → ℝ) (x : V) := -∑ j,axisSlope (axisSlope f j) j x

theorem mode_along (t : ℝ) :
    mode hr k (along x j t) =
      cos (t * momentum R k j) * mode hr k x -
      sin (t * momentum R k j) * mode hr (mate k) x := by
  have he : turn R (t • (osAxis j).val) k=t*momentum R k j := by
    change ⟪phaseVector k,R⁻¹ • t • (osAxis j).val⟫=_
    rw [real_inner_smul_right,real_inner_smul_right,real_inner_comm,axis_read,
      momentum,PiLp.smul_apply,smul_eq_mul]
    ring
  have h := sideband R k x (t • (osAxis j).val)
  rw [horizontal,vertical,he] at h
  unfold mode along
  rw [eq_add_of_sub_eq h]
  ring

theorem axis_mode :
    HasDerivAt (fun t => mode hr k (along x j t))
      (-(momentum R k j)*mode hr (mate k) x) 0 := by
  have ht := (hasDerivAt_id' (0:ℝ)).mul_const (momentum R k j)
  simp_rw [mode_along]
  simpa only [one_mul,zero_mul,Real.sin_zero,Real.cos_zero,neg_zero,zero_sub,neg_mul] using
    (ht.cos.mul_const (mode hr k x)).sub (ht.sin.mul_const (mode hr (mate k) x))

theorem axis_second :
    axisSlope (axisSlope (mode hr k) j) j x = -(momentum R k j)^2 * mode hr k x := by
  have hi : axisSlope (mode hr k) j = fun y => -(momentum R k j)*mode hr (mate k) y :=
    funext fun y => (axis_mode hr k y j).deriv
  have hm : mate (mate k) = k := Subtype.ext (neg_neg _)
  have hn : momentum R (mate k) j = -momentum R k j := by
    simp [momentum,mate,phaseVector]
  rw [hi,axisSlope,((axis_mode hr (mate k) x j).const_mul (-(momentum R k j))).deriv,hm,hn]
  ring

theorem eigenvalue :
    negativeLaplacian (mode hr k) x = ‖momentum R k‖^2 * mode hr k x := by
  simp only [negativeLaplacian,axis_second,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,
    sq_abs,neg_mul,Finset.sum_neg_distrib,neg_neg,Finset.sum_mul]

def fundamental : MeanZeroMode :=
  ⟨![1,0,0,0],by intro h;have h0 := congrFun h 0;norm_num at h0⟩

theorem fundamental_frequency : latticeFrequency fundamental=1 := by
  norm_num [latticeFrequency,fundamental,Fin.sum_univ_succ]

theorem fundamental_transverse :
    ⟪phaseVector fundamental,(osAxis 1).val⟫=0 := by
  rw [real_inner_comm,axis_read]
  simp [fundamental,phaseVector]

end UV.SlabPhoton.Harmonics
