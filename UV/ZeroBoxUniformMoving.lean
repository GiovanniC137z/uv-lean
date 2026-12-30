import UV.ZeroBoxUniformIntegral

/-! Joint convergence of the completed graph coefficient as both the box and the external parameters move. A compact family requires a single size threshold at every given precision. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.BoxLimit.Uniform

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.CommonSink UV.SectorPlane.CTPacketGraph
local notation "V" => OSFourSpace

open Source
variable {E : Type} {n : ℕ} [Fintype E] [DecidableEq E]
  (G : CTPacketGraph E n) (R : WilsonIncidenceBasis G.Row)
  (L : E → CTPhoton) {T : Type} [Fintype T] [DecidableEq T]
  {v a : ℝ} (g : GradedGaugeCutoff v) (hv : 0<v) (ha : 0<a)
  {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (M : GradedMatterModel ι)
  (D : (c : Option (Fin n)) → CornerData (chargeRole G L c (T:=T)))
  {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

variable {Y : Type} [TopologicalSpace Y] [FirstCountableTopology Y]
  {y : ((X × (Fin n → V)) × Chart R) → T → V} (hy : Continuous y)
  {w : ((X × (Fin n → V)) × Chart R) → ℂ} (hw : Amplitude M g a (transfer G R) w)
  (s : Sides) {t : Y → Fin n → V} (ht : Continuous t)
  (hu : ∀ z j, j ∉ G.marked → t z j = 0) (hn : ∀ z, G.Nonexceptional (t z))

include hv ha hy hw ht hu hn

omit [FirstCountableTopology Y] in
theorem source_moving {x : ℕ → Y → X} {u : Y → X}
    (hx : ∀ i, Tendsto i atTop atTop → ∀ (z : ℕ → Y) b, Tendsto z atTop (𝓝 b) →
      Tendsto (fun j => x (i j) (z j)) atTop (𝓝 (u b))) :
    Moving (fun i b => box G R L g M D a y w (s.step i) (x i b) (s.snap i (t b)))
      (fun b => bulk G R L g M D a y w (u b) (t b)) := by
  intro i hi z b hb
  exact source_fixed G R L g hv ha M D
    (s.track G hi ((ht.tendsto b).comp hb) (fun j => hu (z j)) (hn b))
    (hx i hi z b hb) hy hw

theorem source_compact [CompactSpace Y] {x : ℕ → Y → X} {u : Y → X}
    (hx : ∀ i, Tendsto i atTop atTop → ∀ (z : ℕ → Y) b, Tendsto z atTop (𝓝 b) →
      Tendsto (fun j => x (i j) (z j)) atTop (𝓝 (u b))) :
    Continuous (fun b => bulk G R L g M D a y w (u b) (t b)) ∧
    TendstoUniformly (fun i b => box G R L g M D a y w (s.step i) (x i b) (s.snap i (t b)))
      (fun b => bulk G R L g M D a y w (u b) (t b)) atTop := by
  have h := source_moving G R L g hv ha M D hy hw s ht hu hn hx
  exact ⟨h.continuous,h.compact⟩

end UV.BoxLimit.Uniform
