import UV.ZeroKuboSensor

/-! A measurable kernel obtained by sampling any bounded matrix on a finite labelling. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Cells

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.ExpandedFredholm UV.BoundedHop
open scoped ENNReal ComplexInnerProductSpace ComplexConjugate


variable {X I : Type} [MeasurableSpace X] [Fintype I] (q : Labelling X I)
    (M : Matrix I I ℂ)

theorem read_measurable :
    Measurable (fun p : X × X => M (q.site p.1) (q.site p.2)) := by
  intro S _
  have h : (fun p : X × X => M (q.site p.1) (q.site p.2)) ⁻¹' S =
      ⋃ k ∈ {k : I × I | M k.1 k.2 ∈ S},
        {x | q.site x=k.1} ×ˢ {x | q.site x=k.2} := by
    ext p
    constructor
    · intro hp
      exact mem_iUnion₂.mpr ⟨(q.site p.1,q.site p.2),hp,rfl,rfl⟩
    · intro hp
      obtain ⟨k,hk,hi,hj⟩ := mem_iUnion₂.mp hp
      change M (q.site p.1) (q.site p.2) ∈ S
      rw [show q.site p.1=k.1 from hi,show q.site p.2=k.2 from hj]
      exact hk
  rw [h]
  exact MeasurableSet.biUnion (Set.to_countable _) fun k _ =>
    (q.measurable k.1).prod (q.measurable k.2)

def sampled {C : ℝ} (hc : 0≤C) (h : ∀ i j,‖M i j‖≤C) : SlabKernel.Bounded X where
  val x y := M (q.site x) (q.site y)
  measurable := read_measurable q M
  bound := C
  nonneg := hc
  bounded _ _ := h _ _

end UV.SlabPhoton.Cells
