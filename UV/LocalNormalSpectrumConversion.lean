import UV.LocalNormalSpectrumComponents
import UV.MagneticConversionResult

/-! For the conversion model the two incidences of a contact sample the same field at the same site. Component moments are integrable on the common probability space. Products of connected blocks remain outside the normal expectation, as in the expansion. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal SchwartzMap Classical
namespace UV.LocalNormal.Spectrum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
open UV.MovingGauss UV.RootMagneticPhysicalFourier
local notation "S" => Spatial
local notation "R" => (Measure.restrict (volume : Measure ℝ) (Ioi 0))
variable {M t s : ℝ} {h : S → ℝ}
open UV.SlabPhoton UV.SlabPhoton.Vacuum UV.OpticalMoment.SlabOrder ProbabilityTheory
variable {I J : Type}

variable {H : Packet h} {m : 0 < M} {b : HilbertBasis I ℝ Ambient}
namespace Process
variable (A : Process H m b)

variable (P : Depth)

theorem vertex_regular (B : Cluster.Block) (i : B.Site) (p : B.Slot → S) :
    regular (B.vertex P i p) := by
  have k : B.vertex P i p = B.boostedVertex P 0 i p := by
    funext x
    simp only [Cluster.Block.vertex,Cluster.Block.boostedVertex,Depth.boosted,pow_zero,one_mul]
  rw [k]
  exact (B.boosted_tameness P 0 i).pre (fun _ : Unit => p)

def conversionBlock (B : Cluster.Block) (t : B.Site → ℝ) (p : B.Slot → S) (x : B.Pos) : ℂ :=
  B.phaseProduct p x * Cluster.connected
    (A.table t (anchor x) (fun i => B.vertex P i p)) Finset.univ

theorem conversion_block (v : massive M h 0 0 = 1)
    (B : Cluster.Block) (t : B.Site → ℝ) (p : B.Slot → S) (x : B.Pos) :
    A.allIntegrable t (anchor x) (fun i => B.vertex P i p) ∧
    A.conversionBlock P B t p x = B.kernel P (normal H m v) t p x := by
  obtain ⟨k,r⟩ := A.table_agrees v t (anchor x) (fun i => vertex_regular P B i p)
  refine ⟨k,?_⟩
  rw [conversionBlock,r]
  rfl

def conversionLayout {d : ℕ} (G : Cluster.Layout d) (t : G.Times)
    (p : G.Inc → S) (x : G.Centers) :=
  ∏ i, A.conversionBlock P (G.part i) (t i) (G.extract p i) (x i)

theorem conversion_layout (v : massive M h 0 0 = 1) {d : ℕ} (G : Cluster.Layout d)
    (t : G.Times) (p : G.Inc → S) (x : G.Centers) :
    A.conversionLayout P G t p x = G.integrand P (normal H m v) t p x :=
  Finset.prod_congr rfl fun _ _ => (A.conversion_block P v _ _ _ _).2

variable {P} {pol : UV.Conversion.Polarization} {n l : ℕ}

def conversionTerm (W : Cluster.Wick P pol n l)
    (z : Cluster.Wick.Variables n l × W.Relative) :=
  W.transfer z.1 * A.conversionLayout P (W.D.layout P pol)
    (W.D.clocks P pol z.1.1) (W.A z.1.2 + W.shift) z.2

theorem conversion_order (v : massive M h 0 0 = 1) (W : Cluster.Wick P pol n l) (T : ℝ) :
    Integrable (A.conversionTerm W) (((times T n).prod volume).prod volume) ∧
    (∫ z, A.conversionTerm W z ∂((times T n).prod volume).prod volume) =
      ∫ y, W.tested (normal H m v) y ∂(times T n).prod volume := by
  have k : A.conversionTerm W = W.raw (normal H m v) := by
    funext z
    rw [conversionTerm,A.conversion_layout P v]
    rfl
  rw [k]
  exact ⟨W.raw_i _ _,W.fubini _ _⟩

end Process

end UV.LocalNormal.Spectrum
