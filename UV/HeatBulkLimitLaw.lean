import UV.HeatBulkAgreement
import UV.HeatBulkSpectrumLaw

/-! Existence for every diverging sequence and identification against arbitrary already-convergent subsequences, allowing unrelated limit probability spaces. -/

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
namespace Model
variable (M:Model) (B:Box)
open Fourier Testing
set_option synthInstance.maxHeartbeats 150000
variable {D:Law} (Y:State D Tests) (t:ℕ→Box)

def tends:Prop:=State.Weak (A:=M.law ∘ t) (fun i=>(Run.boxState M (t i)).state) Y
def limitLaw:Prop:=∃ u:ℕ→Box,Large u ∧ M.tends Y u

theorem subsequence (b:Large t):∃ s:ℕ→ℕ,StrictMono s ∧
    ∃ P:Law,∃ Z:State P Tests,M.tends Z (t ∘ s):=by
  obtain ⟨s,r,⟨G⟩⟩:=M.choose_run t b
  exact ⟨s,r,G.P,G.bulk.state,G.converges⟩

theorem identify (l:M.limitLaw Y):
    ∃ u:ℕ→Box,∃ G:M.Run u,Agreement.Same Y G.bulk.state:=by
  obtain ⟨u,a,b⟩:=l
  obtain ⟨s,r,⟨G⟩⟩:=M.choose_run u a
  refine ⟨u ∘ s,G,fun g=>?_⟩
  exact tendsto_nhds_unique ((b g).2.2.comp r.tendsto_atTop) (G.converges g).2.2

def largeBox (R:ℝ):Box:=⟨max 1 R,le_max_left ..⟩
theorem cofinal (u:ℕ→ℝ) (l:Tendsto u atTop atTop):
    Large (largeBox ∘ u) ∧ ∀ᶠ i in atTop,(largeBox (u i)).R=u i:=by
  have e:∀ᶠ i in atTop,(largeBox (u i)).R=u i:=
    (l.eventually (eventually_ge_atTop 1)).mono fun _=>max_eq_right
  exact ⟨l.congr' (EventuallyEq.symm e),e⟩

end Model
end Volume
end UV.HeatBulk
