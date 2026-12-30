import UV.ZeroBoxUniformProduct

/-! Unrestricted external readings and the marked transfer columns give surjective maps to the spatial coordinates. The same label may be selected several times. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.BoxLimit.Uniform

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.CommonSink UV.SectorPlane.CTPacketGraph
local notation "V" => OSFourSpace

variable {E : Type} {n : ℕ} (G : CTPacketGraph E n)
  (R : WilsonIncidenceBasis G.Row) {J : Type}

def column (i : J ⊕ ↥G.marked) : G.PacketSpace R J →ₗ[ℝ] Spatial where
  toFun z := spaceProjection (Sum.elim z.1 z.2.1 i)
  map_add' z x := by cases i <;> simp
  map_smul' t z := by cases i <;> simp

theorem column_onto (i : J ⊕ ↥G.marked) : Function.Surjective (column G R i) := by
  intro x
  let w := orderedPhotonChart.symm (0,x)
  have h : spaceProjection w = x := by
    change point w = x
    unfold w
    rw [point,MeasurableEquiv.apply_symm_apply]
  refine ⟨(fun _ => w,fun _ => w,0),?_⟩
  cases i <;> exact h

end UV.BoxLimit.Uniform
