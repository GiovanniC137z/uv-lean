import UV.ZeroBoxGraph
import UV.ZeroBoxSigned

/-! With the only external source at the grounded corner there is no excluded external charged momentum. In particular the geometric-time momentum, including zero, is unrestricted. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

open UV.SectorPlane.CTPacketGraph
variable {E : Type} {n : ℕ} [Fintype E] [DecidableEq E]
  (G : CTPacketGraph E n) (R : WilsonIncidenceBasis G.Row)
variable (L : E → CTPhoton) {T : Type} [Fintype T] [DecidableEq T]
local notation "Corner" => Option (Fin n)
local notation "End" => E × Bool
local notation "Leg" => (E × Bool) ⊕ T

open scoped SchwartzMap
variable {v a : ℝ} (g : GradedGaugeCutoff v) (hv : 0<v) (ha : 0<a)
  {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {H : RootedHopping ι} {m : ℝ} (hm : 0<m)
  {F : Option (Fin n) → ℝ → (((E × Bool) ⊕ T) → OSFourSpace) → ℂ} {f : Option (Fin n) → (((E × Bool) ⊕ T) → OSFourSpace) → ℂ}
  (hc : ∀ c,Vertex H m (chargeRole G L c) (F c) (f c))
  {d : ℕ → ℝ}

omit [Fintype E] [DecidableEq E] in
theorem grounded_zero (h : G.marked=∅) : G.Nonexceptional 0 := by
  exact ⟨fun _ _ => rfl,fun _ hn => (hn (by rw [h];simp)).elim⟩

omit [Fintype E] [DecidableEq E] in
theorem unit_mesh (h : G.marked=∅) {ρ : ℕ → ℝ} (hp : ∀ i,1≤ρ i)
    (ht : Tendsto ρ atTop atTop) :
    MeshData G (fun i => reciprocal (ρ i)) (fun _ => 0) 0 :=
  ⟨fun i => (reciprocal_positive (hp i)).1,fun i => (reciprocal_positive (hp i)).2,
    reciprocal_limit ht,tendsto_const_nhds,
    fun _ _ => by rw [Pi.zero_apply,show point 0=0 from map_zero spaceProjection];exact grid_zero _,
    fun _ _ _ => rfl,grounded_zero G h⟩

local notation "Active" => (V × (Fin n → V)) × Chart R

include hv ha hm hc in
theorem charged_two_point (h : G.marked=∅) {ρ : ℕ → ℝ} (hp : ∀ i,1≤ρ i)
    (ht : Tendsto ρ atTop atTop)
    {x : ℕ → V} {u : V} (hu : Tendsto x atTop (𝓝 u))
    {y : Active → T → V} (hy : Continuous y) {w : Active → ℂ}
    (hw : Regular (transfer G R) w) :
    let δ := fun i => reciprocal (ρ i)
    Tendsto (fun i => ∫ z,chargedBox (transfer G R) y w F (δ i) ((x i,0),emit (δ i) ∘ z) *
        (direct G g L a (R.flow 0 (emit (δ i) ∘ z)) : ℂ)
      ∂Measure.pi (fun _ : R.Chord => ticks (δ i))) atTop
      (𝓝 (∫ z,charged (transfer G R) y w f ((u,0),z) * (direct G g L a (R.flow 0 z) : ℂ))) :=
  fixed_graph G R L g hv ha hm hc (unit_mesh G h hp ht) hu hy hw

theorem coefficient_limit {B : Type*} (U : Finset B) {A : B → ℕ → ℂ} {z : B → ℂ}
    (c : B → ℂ) (h : ∀ i∈U,Tendsto (A i) atTop (𝓝 (z i))) :
    Tendsto (fun n => ∑ i∈U,c i*A i n) atTop (𝓝 (∑ i∈U,c i*z i)) :=
  tendsto_finset_sum _ fun i hi => (h i hi).const_mul _

end UV.BoxLimit