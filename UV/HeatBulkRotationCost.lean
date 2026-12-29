import UV.HeatBulkAction
import UV.ZeroKuboVacCharacteristic

/-! The transpose moves the rotation from a sample to a test. Hence the Gaussian characteristic functional is preserved on every finite set of coordinates. -/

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
namespace Action
variable (A:Action)

open SlabPhoton.Vacuum (character white_cylinder)
theorem duality (s:Finset Key) (u v:Sample):
    SlabPhoton.cylinder (span s) u (A.act v)=SlabPhoton.cylinder (span s) (A.adj.act u) v:=by
  simp only [SlabPhoton.cylinder,act,adj,mul_add,add_mul,Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl;intros;ring
  rw [←perm s (fun i=>u i*(A.s i.1*v (flip i)))]
  refine Finset.sum_congr rfl fun i _=>?_
  simp only [twice,show (flip i).1=mate i.1 from rfl]
  ring

theorem cost (s:Finset Key) (u:Sample):
    SlabPhoton.cost (span s) (A.act u)=SlabPhoton.cost (span s) u:=by
  simp only [SlabPhoton.cost,sq]
  change SlabPhoton.cylinder _ (A.act u) (A.act u)=SlabPhoton.cylinder _ u u
  rw [duality,inverse]

theorem rotating (s:Finset Key) (u:Sample):
    (∫ x,character (SlabPhoton.cylinder (span s) u (A.act x)) ∂white Key)=
    ∫ x,character (SlabPhoton.cylinder (span s) u x) ∂white Key:=by
  simp_rw [duality]
  have h:=white_cylinder (span s) (A.adj.act u) 1
  rw [A.adj.cost] at h
  simpa only [one_mul] using h.trans (white_cylinder (span s) u 1).symm

def crop (s:Finset Key) (u:s→ℝ):Sample:=fun i=>if h:i∈s then u ⟨i,h⟩ else 0

theorem projection (s:Finset Key) (u:EuclideanSpace ℝ s) (X:Sample):
    ⟪WithLp.toLp 2 (s.restrict X),u⟫=SlabPhoton.cylinder (span s) (crop s u) X:=by
  simp only [PiLp.inner_apply,SlabPhoton.cylinder]
  rw [←Finset.sum_subset (show s⊆span s from Finset.subset_union_left)
    (f:=fun i=>crop s u i*X i) (fun i _ h=>by simp [crop,h])]
  rw [←Finset.sum_attach s]
  exact Finset.sum_congr rfl fun i _=>by simp [crop]

end Action
end Volume
end UV.HeatBulk
