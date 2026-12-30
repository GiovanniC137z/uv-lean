import UV.ZeroBoxUniformMesh

/-! The finite box and continuum use the same action, the same width, the same normalized photon factors and the same marked incidence data. -/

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
  {v : ℝ} (g : GradedGaugeCutoff v)
  {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (M : GradedMatterModel ι)
  (D : (c : Option (Fin n)) → CornerData (chargeRole G L c (T:=T)))
  {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

variable (a : ℝ) (y : ((X × (Fin n → V)) × Chart R) → T → V)
    (w : ((X × (Fin n → V)) × Chart R) → ℂ)

/-- The coefficient with the translation delta removed. -/
def box (d : ℝ) (x : X) (b : Fin n → V) : ℂ :=
  ∫ z,chargedBox (transfer G R) y w (fun c => (D c).boxValue M) d ((x,b),emit d ∘ z) *
    (direct G g L a (R.flow b (emit d ∘ z)) : ℂ)
      ∂Measure.pi (fun _ : R.Chord => ticks d)

def bulk (x : X) (t : Fin n → V) : ℂ :=
  ∫ z,charged (transfer G R) y w (fun c => (D c).limitValue M) ((x,t),z) *
    (direct G g L a (R.flow t z) : ℂ)

end UV.BoxLimit.Uniform
