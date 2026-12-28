import UV.ZeroBoxRoute
import UV.ZeroBoxLattice

/-! On a reciprocal grid the initial carrier shift and every signed sum of transfers are lattice vectors. This precedes the segment interpolation, which generally is not a lattice shift. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

variable {S L : Type*} [MeasurableSpace S] [DecidableEq L] [Fintype L]
local notation "Args" => S × (L → V)

omit [DecidableEq L] in
theorem signed_grid {d : ℝ} (p : PathData S L) (s : S) (q : L → V)
    (hp : Grid d (point (p.offset s))) (hq : ∀ i,Grid d (point (q i)))
    (h : ∀ i,p.ratio i s=0 ∨ p.ratio i s=1 ∨ p.ratio i s= -1) :
    Grid d (point (p.vec (s,q))) := by
  change Grid d (spaceProjection (p.offset s+∑ j,p.ratio j s • q j))
  rw [map_add,map_sum]
  simp only [map_smul]
  exact hp.add (grid_sum _ (fun i => (hq i).unit (h i)))

def reciprocal (R : ℝ) := R⁻¹

theorem reciprocal_positive {R : ℝ} (hR : 1≤R) : 0<reciprocal R ∧ reciprocal R≤1 :=
  ⟨inv_pos.mpr (zero_lt_one.trans_le hR),inv_le_one_of_one_le₀ hR⟩

theorem reciprocal_limit {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) :
    Tendsto (fun i => reciprocal (R i)) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp hR

theorem reciprocal_volume (R : ℝ) :
    (2*Real.pi)⁻¹ ^ 3 * (reciprocal R)^3 = (2*Real.pi*R)⁻¹ ^ 3 := by
  simp [reciprocal,mul_pow,mul_comm]

end UV.BoxLimit