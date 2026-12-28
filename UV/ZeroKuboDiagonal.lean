import UV.ZeroKuboPositions
import UV.ZeroKuboBackground
import UV.ZeroKuboContinuity

/-! The actual periodic kernel has zero diagonal in every spin basis column on every shifted mesh. All spin slots and winding images are retained. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


open UV.CellSpectrum UV.FurtherCurvatureShell Cells UV.WilsonCharge UV.BoundedHop
open scoped ComplexInnerProductSpace
variable {I : Type} [Fintype I] {b : Frame} {ε a : ℝ} (P : Partition b ε I)
    (y : V) (ha : 0<a) (e m : ℝ) (F : Connection b)

theorem step_same (p q : V) (i : Fin 4) : (step P y ha e F.A).val (p,i) (q,i) = 0 := by
  rw [step_value]
  have he : ∀ i, ∃ u j,spinSlot u j=i := by decide
  obtain ⟨u,j,rfl⟩ := he i
  exact endpoint_same b ha e F.A _ _ u j j

theorem step_zero (k : HalfIndex ⊕ HalfIndex) :
    inner ℂ (blockBasis (position b) k) (SlabKernel.operator (spinVolume b)
      (step P y ha e F.A) (blockBasis (position b) k))=0 := by
  let D := position b
  let i := (blockOrder k).1
  let L := scalarKernel D ha e F.ha i i
  have hh (p q : V) : (step P y ha e F.A).val (p,i) (q,i) = (0:ℂ) * L.val p q := by
    rw [zero_mul,step_same]
  rw [block_vector,spinVector,inject_inner]
  have he := component D _ L i i 0 hh (cellBasis D (blockOrder k).2)
  rw [zero_smul] at he
  exact (congrArg (fun v => inner ℂ (cellBasis D (blockOrder k).2) v) he).trans (inner_zero_right _)

theorem step_det [DecidableEq I] :
    restoredHS (traceData (spinVolume b) m (blockBasis (position b)) (step P y ha e F.A)) =
    (1+model P y e F.A a m).det :=
  determinant_step (spinVolume b) (sites P y) (data P y e F.A a) m (mesh P).r
    (blockBasis (position b)) (site_mass P y) (step P y ha e F.A) (fun _ _ => rfl)
    (step_zero P y ha e F)

end UV.SlabPhoton.Periodic
