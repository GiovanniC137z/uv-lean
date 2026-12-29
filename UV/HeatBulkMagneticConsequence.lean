import UV.HeatBulkMagneticNegative

/-! Time-domain consequence of the bulk magnetic theorem. For one and the same normalized spatial curl mode, every limit has a smooth negative time-reflection test separated from the reflection plane. -/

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

open TimeTest

def FailsReflection (M:Model):Prop:=∃ A:Annulus M,∀ D:Law,∀ Y:State D Tests,
  M.limitLaw Y →
  ∃ F:Scalar,∃ f:SchwartzMap ℝ ℝ,∃ d:ℝ,0<d ∧
    (∀ t x,F (join t x)=f t*A.g.pulse x) ∧
    (∀ x:V,x 0<d→F x=0 ∧ ∀ i,curl F i x=0) ∧
    (∀ x:V,curl F 0 x=0 ∧ ∀ i,reflectedTest (curl F) i x=curl F i (mirror x)) ∧
    Integrable (fun x=>Y.z x (reflectedTest (curl F))*Y.z x (curl F)) D.μ ∧
    (∫ x,Y.z x (reflectedTest (curl F))*Y.z x (curl F) ∂D.μ)<0

theorem Obstruction.reflection (b:Obstruction M):FailsReflection M:=by
  obtain ⟨A,r⟩:=b
  refine ⟨A,fun D Y l=>?_⟩
  obtain ⟨K,h,_⟩:=(r D Y l).2.2
  obtain ⟨F,⟨f,e⟩,⟨a,p,i⟩,⟨c,v,j⟩,m,z⟩:=A.negative Y h
  exact ⟨F,f,min a c,lt_min p v,e,fun x t=>
    ⟨i x (lt_min_iff.mp t).1,j x (lt_min_iff.mp t).2⟩,fun x=>⟨rfl,fun _=>rfl⟩,m,z⟩

theorem bulk_reflection_obstruction_uv {a m:ℝ} (ha:0<a) (hm:0<m):
    ∃ r c ε:ℝ,0<r ∧ 0<c ∧ 0<ε ∧ ∀ e:ℝ,|e|<ε →
      ∃ h:Regime a hm e r c,
        let L:Model:=⟨a,m,e,ha,hm,r,c,h⟩
        L.Accumulates ∧ L.AllLimits ∧ (e≠0→Obstruction L ∧ FailsReflection L):=by
  obtain ⟨r,c,ε,p,d,t,l⟩:=bulk_magnetic_uv ha hm
  refine ⟨r,c,ε,p,d,t,fun e b=>?_⟩
  obtain ⟨h,z,w,u⟩:=l e b
  exact ⟨h,z,w,fun j=>⟨u j,(u j).reflection⟩⟩

end Magnetic
end Volume
end UV.HeatBulk
