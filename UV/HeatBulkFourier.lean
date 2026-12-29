import UV.HeatBulkDetectorPoint
import UV.PhotonLimitCancel

/-! Real Fourier coordinates with angular phase. The full four-dimensional Helmholtz operator acts on the Schwartz test before smearing. -/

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
open scoped Classical
namespace Fourier
abbrev Scalar:=SchwartzMap V ℝ
abbrev Tests:=Fin 4→Scalar
variable (p:V) (r:ℝ) (f:Scalar)

def d (i:Fin 4):Scalar→L[ℝ] Scalar:=SchwartzMap.pderivCLM ℝ (osAxis i).val
def helm:Scalar→L[ℝ] Scalar:=ContinuousLinearMap.id ℝ Scalar -
  (d 0).comp (d 0) - (d 1).comp (d 1) - (d 2).comp (d 2) - (d 3).comp (d 3)
def restore:Scalar→L[ℝ] Scalar:=helm.comp (helm.comp helm)
def grad (f:Scalar):Tests:=fun i=>d i f
theorem helm_eq:helm f=f-d 0 (d 0 f)-d 1 (d 1 f)-d 2 (d 2 f)-d 3 (d 3 f):=rfl
theorem restore_eq:restore f=helm (helm (helm f)):=rfl

def tone (p:V) (r:ℝ) (x:V):=Real.cos (⟪p,x⟫+r)
def listen (p:V) (r:ℝ) (f:Scalar):=∫ x,tone p r x*f x

theorem tone_int:Integrable (fun x=>tone p r x*f x):=by
  apply (show Integrable f (volume:Measure V) from f.integrable).norm.mono'
  · exact ((show Continuous (tone p r) by unfold tone;fun_prop).mul f.continuous).aestronglyMeasurable
  filter_upwards with x
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (by rw [Real.norm_eq_abs];exact Real.abs_cos_le_one _)

theorem line (i:Fin 4) (x:V):
    HasLineDerivAt ℝ (tone p r) (p i*tone p (r+π/2) x) x (osAxis i).val:=by
  have e:⟪p,(osAxis i).val⟫=p i:=by rw [real_inner_comm,axis_read]
  have a:HasDerivAt (fun t:ℝ=>⟪p,x⟫+t*p i+r) (p i) 0:=by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (p i)).const_add ⟪p,x⟫).add_const r
  rw [show p i*tone p (r+π/2) x= -sin (⟪p,x⟫+(0:ℝ)*p i+r)*p i by
    rw [tone,←add_assoc,Real.cos_add_pi_div_two,zero_mul,add_zero,mul_comm]]
  unfold HasLineDerivAt
  convert a.cos using 1
  simp [tone,inner_add_right,real_inner_smul_right,e]

end Fourier
end Volume
end UV.HeatBulk
