import UV.HeatBulkMagneticNormalize

/-! A single real spatial window chosen before the limit state works at every carrier frequency. Its squared radial width can be made strictly smaller than the relative soft deficit times the inner squared radius. -/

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

structure Annulus (M:Model) where
  g:Window S
  b:ℝ
  ε:ℝ
  pos:0<b
  width:0<ε
  narrow:ε<M.c*M.e^2*b
  small:b+(b+ε)<M.r^2
  localize:∀ k,g.val k≠0 → ‖k‖^2∈Ioo b (b+ε)
  normalized:(∫ k,g.weight k)=1

theorem normalized_band {b ε:ℝ} (x:0<b) (h:0<ε):∃ g:Window S,
    (∀ k,g.val k≠0 → ‖k‖^2∈Ioo b (b+ε)) ∧ (∫ k,g.weight k)=1:=by
  let U: Set S:={k|‖k‖^2∈Ioo b (b+ε)}
  have a:IsOpen U:=isOpen_Ioo.preimage (continuous_norm.pow _)
  let u:=√(b+ε/2)
  let p:S:=EuclideanSpace.single 0 u
  have v:0<u:=Real.sqrt_pos.2 (by positivity)
  have l:p 0≠0:=by simpa [p,EuclideanSpace.single_apply] using v.ne'
  have z:p∈U:=by
    change ‖p‖^2∈Ioo b (b+ε)
    rw [show ‖p‖=u by simp [p,Real.norm_eq_abs,abs_of_pos v],show u^2=b+ε/2 from
      Real.sq_sqrt (by positivity)]
    exact ⟨by linarith,by linarith⟩
  obtain ⟨g,o,d⟩:=localize a (fun i r=>by simpa [U] using r) z
  obtain ⟨s,_,e⟩:=g.normalizes p o.ne' l
  exact ⟨g.scaled s,fun i r=>d i (fun y=>r (by simp [Window.scaled,y])),e⟩

theorem annulus (M:Model) (e:M.e≠0):Nonempty (Annulus M):=by
  let b:=M.r^2/4
  let ε:=M.c*M.e^2*b/2
  have p:0<b:=div_pos (pow_pos M.reg.radius _) (by norm_num)
  have q:0<M.c*M.e^2*b:=mul_pos (mul_pos M.reg.margin (sq_pos_of_ne_zero e)) p
  have w:0<ε:=half_pos q
  obtain ⟨g,h,v⟩:=normalized_band p w
  refine ⟨⟨g,b,ε,p,w,half_lt_self q,?_,h,v⟩⟩
  have t:=mul_lt_of_lt_one_left p M.reg.scale
  unfold ε
  have c:M.r^2=4*b:=by unfold b;ring
  linarith

end Magnetic
end Volume
end UV.HeatBulk
