import UV.ZeroKuboPeriod
import UV.HeatLinkMaxwellCovariance
import UV.ZeroKuboDensity

/-! A fixed cylinder may use any individual signed mode and unit axis. It is unchanged in every sufficiently large finite projection, also for a non-initial finite set. -/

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


open scoped Classical
variable {s : Finset MeanZeroMode} {t : Finset (ModeSlot 4)}
  (h : t.image Prod.fst ⊆ s) (u : Sample)

def restrictedTest (s : Finset MeanZeroMode) (t : Finset (ModeSlot 4)) (u : Sample) :=
  fun i => if embed s i ∈ t then u (embed s i) else 0

include h
theorem through_slots (v : Sample) :
    (∑ i : Slots s, if embed s i∈t then v (embed s i) else 0) = ∑ i∈t,v i := by
  let M := Finset.univ.image (embed s)
  have ht : t ⊆ M := by
    intro i hi
    have he : i.1 ∈ s := h (Finset.mem_image_of_mem Prod.fst hi)
    exact Finset.mem_image.mpr ⟨(⟨i.1,he⟩,i.2),Finset.mem_univ _,rfl⟩
  let f := fun i => if i∈t then v i else 0
  have hu : (∑ i∈M,f i)=∑ i∈t,f i :=
    (Finset.sum_subset ht (fun i _ hi => if_neg hi)).symm
  rw [show M=Finset.univ.image (embed s) from rfl,Finset.sum_image (embed_inj s).injOn] at hu
  exact hu.trans (Finset.sum_congr rfl fun i hi => if_pos hi)

theorem restrict_power : power (restrictedTest s t u)=cost t u := by
  simpa only [power,restrictedTest,ite_pow,zero_pow (show 2≠0 by decide),cost]
    using through_slots h (fun i => u i^2)

theorem restrict_pairing (X : Sample) :
    pairing (restrictedTest s t u) (cut s X)=cylinder t u (standardized X) := by
  simpa only [pairing,restrictedTest,ite_mul,zero_mul,cut,cylinder]
    using through_slots h (fun i => u i*standardized X i)

end UV.SlabPhoton.Harmonics
