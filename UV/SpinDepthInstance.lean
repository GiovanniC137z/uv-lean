import UV.SpinDepth
import UV.CTRootedDepthModel

/-! Instantiate the entire family of straight-link charged marks at
one positive depth with the same mass and the same fixed box. -/
noncomputable section
open Matrix Real MeasureTheory
open scoped Matrix.Norms.L2Operator SchwartzMap

namespace UV.SectorPlane

def spinDepthModel (S : SpinClifford) (v : ℝ) {κ m : ℝ} (hκ : 0<κ) (hm : 0<m)
    (spacing : Fin 3 → ℝ) (hs : ∀ i,0<spacing i) : CTDepthModel (Fin 4) where
  M := fun r => spinModel S v hκ r.2.1 hm spacing hs
  m := m
  mass := fun _ => rfl
  pos := hm
  bounds := by
    intro d
    obtain ⟨C,hC,b⟩ := spin_depth_bounds S v hκ (hs 0) (hs 1) (hs 2) d
    exact ⟨C,hC,fun r => (b r r.2.1 r.2.2).2.2⟩

end UV.SectorPlane
