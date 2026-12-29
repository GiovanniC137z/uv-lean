import UV.HeatBulkBox

/-! Point inversion about the cell center preserves its physical measure. The partition is taken on the closed box so that boundary points satisfy the same mesh estimate. -/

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
namespace Mirror
variable {R:ℝ} (hr:0<R)

def top (R:ℝ):Fin 4→ℝ:=fun _=>2*π*R
def cell (R:ℝ):Set V:=WithLp.ofLp ⁻¹' Icc (0:Fin 4→ℝ) (top R)
def mirror (R:ℝ) (x:V):V:=WithLp.toLp 2 (top R)-x

theorem mem (R:ℝ) (x:V):x∈cell R ↔ (∀ i,0≤x i) ∧ ∀ i,x i≤top R i:=Iff.rfl

theorem compact (R:ℝ):IsCompact (cell R):=by
  have e:cell R=(WithLp.toLp 2) '' Icc (0:Fin 4→ℝ) (top R):=by
    ext x
    exact ⟨fun h=>⟨x.ofLp,h,rfl⟩,by rintro ⟨_,h,rfl⟩;exact h⟩
  rw [e]
  exact isCompact_Icc.image (by fun_prop)

theorem incl:ZSpan.fundamentalDomain (frame hr)⊆cell R:=by
  rw [box_eq hr]
  intro x h
  rw [mem]
  exact ⟨fun i=>(h i trivial).1,fun i=>(h i trivial).2.le⟩

theorem reflect (R:ℝ) (x:V) (h:x∈cell R):mirror R x∈cell R:=by
  rw [mem] at *
  exact ⟨fun i=>sub_nonneg.mpr (h.2 i),fun i=>sub_le_self _ (h.1 i)⟩

theorem invol (R:ℝ) (x:V):mirror R (mirror R x)=x:=sub_sub_cancel _ _
theorem volume_eq :cellVolume (frame hr)=volume.restrict (cell R):=by
  rw [cellVolume,box_eq]
  apply Measure.restrict_congr_set
  exact (PiLp.volume_preserving_ofLp (Fin 4)).quasiMeasurePreserving.preimage_ae_eq
    (Measure.univ_pi_Ico_ae_eq_Icc (f:=0) (g:=top R) (μ:=fun _=>volume))

theorem preserves:MeasurePreserving (mirror R) (cellVolume (frame hr)) (cellVolume (frame hr)):=by
  have h:MeasurePreserving (mirror R) volume volume:=by
    unfold mirror
    simp only [sub_eq_add_neg]
    exact (measurePreserving_add_left volume (WithLp.toLp 2 (top R):V)).comp (Measure.measurePreserving_neg volume)
  have e:mirror R ⁻¹' cell R=cell R:=by
    ext x
    exact ⟨fun a=>invol R x ▸ reflect R (mirror R x) a,reflect R x⟩
  have d:=h.restrict_preimage (compact R).measurableSet
  rw [e] at d
  rw [volume_eq]
  exact d

end Mirror
end Volume
end UV.HeatBulk
