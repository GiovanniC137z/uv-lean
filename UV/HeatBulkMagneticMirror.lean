import UV.HeatBulkMagneticReflected

/-! Reflection in the selected carrier coordinate fixes every spatial unit axis. It commutes with the actual spatial curl and reverses the center of an even profile. -/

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
open Detector PhotonLimit
open scoped Classical
open Fourier Testing
namespace Magnetic
open scoped FourierTransform
set_option synthInstance.maxHeartbeats 160000
variable (q:ℝ) (k:S) (p:V)
variable {M:Model} {K:V→V→V→ℝ} (H:M.Spectrum K)
variable (u:Window ℝ) (g:Window S)
namespace TimeTest
open PhotonLimit.Tempered
open Metric
open scoped SchwartzMap
variable (f:SchwartzMap ℝ ℝ) (w:SchwartzMap S ℝ)

def mirror:V≃L[ℝ]V:=resolve.trans
  (((ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ S)).trans resolve.symm)
theorem mirrored (t:ℝ) (x:S):mirror (join t x)=join (-t) x:=by
  change join (-(split (join t x)).1) (split (join t x)).2=_
  rw [split_join]

theorem fixed (i:Fin 4) (r:i≠0):mirror (axis i)=axis i:=by
  have z:(split (axis i)).1=0:=by
    change axis i 0=0
    simp [axis,osAxis,EuclideanSpace.single_apply,Ne.symm r]
  change join (-(split (axis i)).1) (split (axis i)).2=_
  rw [show -(split (axis i)).1=(split (axis i)).1 by rw [z,neg_zero],join_split]

def flip:Scalar→L[ℝ] Scalar:=SchwartzMap.compCLMOfContinuousLinearEquiv ℝ mirror
theorem flip_read (F:Scalar) (x:V):flip F x=F (mirror x):=rfl
theorem flip_d (F:Scalar) (i:Fin 4) (r:i≠0):Fourier.d i (flip F)=flip (Fourier.d i F):=by
  ext x
  have l:=((F.hasFDerivAt (mirror x)).comp x (mirror.toContinuousLinearMap.hasFDerivAt (x:=x))).fderiv
  change fderiv ℝ (⇑F ∘ ⇑mirror) x (axis i)=fderiv ℝ F (mirror x) (axis i)
  rw [l,ContinuousLinearMap.comp_apply]
  exact congrArg (fderiv ℝ F (mirror x)) (fixed i r)

def reflectedTest:Tests→L[ℝ]Tests:=ContinuousLinearMap.pi fun i=>
  flip.comp (ContinuousLinearMap.proj i)
theorem flip_curl (F:Scalar):reflectedTest (curl F)=curl (flip F):=by
  funext i
  change flip (curl F i)=_
  fin_cases i <;> simp [curl,flip_d _ 1 (by decide),flip_d _ 2 (by decide)]

theorem flip_field (n:ℕ) (t:ℝ):reflectedTest (field g n t)=field g n (-t):=by
  have h:flip (probeAt (pulse n) g t)=probeAt (pulse n) g (-t):=by
    ext x
    obtain ⟨⟨s,y⟩,rfl⟩:=split.symm.surjective x
    change flip _ (join s y)=probeAt _ _ _ (join s y)
    rw [flip_read,mirrored,probe_read,probe_read,show -s-t= -(s- -t) by ring,pulse_even]
  rw [field,field,flip_curl,h]
end TimeTest

end Magnetic
end Volume
end UV.HeatBulk
