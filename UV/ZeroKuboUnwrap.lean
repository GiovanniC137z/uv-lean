import UV.ZeroKuboLocal
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Compactness of one cell gives a common modulus for simultaneous endpoint approximation, including arbitrary common translations of the mesh. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


variable {b : Frame} {a : ℝ} {A : V → V}

theorem uniform_entry (hb : Spaced b) (ha : 0<a) (e : ℝ)
    (hA : Continuous A) (hp : LatticePeriodic b A) (i j : Fin 4) :
    UniformContinuous (fun p : V × V => endpointSpin b a e A p.1 p.2 (i,j)) := by
  rw [Metric.uniformContinuous_iff]
  intro c hc
  let f := fun p : V × V => endpointSpin b a e A p.1 p.2 (i,j)
  have hk := (ZSpan.fundamentalDomain_isBounded b).isCompact_closure
  obtain ⟨δ,hd,h⟩ := Metric.mem_uniformity_dist.mp
    ((hk.prod hk).uniformContinuousAt_of_continuousAt f
      (fun _ _ => (entry_continuous hb ha e hA i j).continuousAt) (Metric.dist_mem_uniformity hc))
  refine ⟨δ,hd,?_⟩
  rintro ⟨x,y⟩ ⟨x',y'⟩ hxy
  let u := -ZSpan.floor b x
  let v := -ZSpan.floor b y
  have hl : dist ((u:V)+x,(v:V)+y) ((u:V)+x',(v:V)+y')<δ := by
    simpa only [Prod.dist_eq,dist_add_left] using hxy
  have hx : (u:V)+x∈closure (ZSpan.fundamentalDomain b) :=
    subset_closure ((cell_hit b x u).mpr rfl)
  have hy : (v:V)+y∈closure (ZSpan.fundamentalDomain b) :=
    subset_closure ((cell_hit b y v).mpr rfl)
  have ht : dist (f ((u:V)+x,(v:V)+y)) (f ((u:V)+x',(v:V)+y')) < c := h hl ⟨hx,hy⟩
  simpa only [f,cell_rebase hp ha e] using ht

end UV.SlabPhoton.Periodic
