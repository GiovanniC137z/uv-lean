import UV.HeatBulkMagneticSmeared

/-! Time windows only need to test open sets away from zero. A compactly supported smooth even window detects any strict gap there. Static weight is therefore immaterial. -/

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

def Away (u:Window ℝ):Prop:=∀ᶠ q in 𝓝 (0:ℝ),u.val q=0
def Matches (f b:ℝ→ℝ):Prop:=
  ∀ u:Window ℝ,Away u→Integrable (traceAt u f) ∧ Integrable (traceAt u (fun q=>b (q^2))) ∧
    (∫ q,traceAt u f q)=∫ q,traceAt u (fun q=>b (q^2)) q

theorem isolate {x:ℝ} (h:0<x) {P:ℝ→Prop} (r:∀ᶠ y in 𝓝 x,P y):
    ∃ u:Window ℝ,Away u ∧ 0<u.val (√x) ∧ ∀ q,u.val q≠0→P (q^2):=by
  let U: Set ℝ:=interior {y|P y} ∩ Ioi (x/2)
  have a:IsOpen U:=isOpen_interior.inter isOpen_Ioi
  have e:x∈U:=⟨mem_interior_iff_mem_nhds.mpr r,half_lt_self h⟩
  let W:= (fun t:ℝ=>t^2) ⁻¹' U
  have v:IsOpen W:=a.preimage (continuous_id.pow 2)
  have t:√x∈W:=(Set.mem_preimage.mpr (by rwa [sq_sqrt h.le]))
  obtain ⟨g,p,c⟩:=localize v (fun q b=>by simpa [W] using b) t
  refine ⟨g,?_,p,fun q l=>interior_subset (c q l).1⟩
  have z:Continuous (fun q:ℝ=>q^2):=continuous_id.pow 2
  filter_upwards [(z.tendsto 0).eventually (gt_mem_nhds
    (by simp [half_pos h]:(0:ℝ)^2<x/2))] with q d
  exact by_contra fun l=>((c q l).2 : x/2<q^2).not_ge d.le

theorem test_int (u:Window ℝ):Integrable (fun q=>u.val q^2):=
  (u.smooth.continuous.pow 2).integrable_of_hasCompactSupport
    (u.compact.comp_left (g:=fun a=>a^2) (by simp))

end Magnetic
end Volume
end UV.HeatBulk
