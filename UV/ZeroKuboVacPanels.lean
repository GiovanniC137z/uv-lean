import UV.ZeroKuboVacCoordinates
import UV.ZeroKuboCylinder

/-! Cofinal projections of the carrier, spatial and polarization indices. The complete free white coordinates stay in the probability space throughout the approximation. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


abbrev Sample := Key → ℝ
theorem canonical : MeasurePreserving (id : Sample → Sample) (white Key) (white Key) :=
  MeasurePreserving.id _
abbrev Panel := Finset Mode × Finset Tone
def window (d : Panel) := Finset.univ.map (embed d.1 d.2)
def cut (d : Panel) (x : Sample) : Coords d.1 d.2 := fun i => x (embed d.1 d.2 i)

theorem cut_law (d : Panel) : MeasurePreserving (cut d) (white Key) (iid (Board d.1 d.2)) :=
  SlabPhoton.coordinates _ (embed d.1 d.2).injective

theorem covers : Tendsto window atTop atTop := by
  classical
  refine tendsto_atTop.mpr fun t => ?_
  let b : Panel := (t.image Prod.fst,t.image (fun i => i.2.2))
  filter_upwards [eventually_ge_atTop b] with d hd
  intro i hi
  have hm : i.1 ∈ d.1 := hd.1 (Finset.mem_image_of_mem _ hi)
  have ht : i.2.2 ∈ d.2 := hd.2 (Finset.mem_image_of_mem (fun j => j.2.2) hi)
  exact Finset.mem_map.mpr ⟨(⟨i.1,hm⟩,i.2.1,⟨i.2.2,ht⟩),Finset.mem_univ _,rfl⟩

def panels := (exists_seq_tendsto (atTop : Filter Panel)).choose
theorem exhaustive : Tendsto panels atTop atTop :=
  (exists_seq_tendsto (atTop : Filter Panel)).choose_spec

def trunc (n : ℕ) := window (panels n)
theorem trunc_limit : Tendsto trunc atTop atTop := covers.comp exhaustive

theorem cut_read {R : ℝ} (hr : 0<R) (a : ℝ) (x : Sample) (n : ℕ) {k : ℕ} (P : Path k) :
    charge (fields hr a (cut (panels n) x)) P=cylinder (trunc n) (feature hr a P) x := by
  rw [expand,cylinder,trunc,window,Finset.sum_map]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end UV.SlabPhoton.Vacuum
