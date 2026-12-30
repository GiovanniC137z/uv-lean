import UV.LocalNormalSpectrumBlock

/-! Connected components of a matter graph evaluated directly on the process. Record the integrability of every product appearing in the cumulant recursion. -/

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

variable {n : ℕ}
local notation "V" => Fin (n+1)
local notation "Z" => ((Fin (n+1) → ℝ) × (Fin n → S))

structure Contribution where
  value : ℂ
  integrable : Prop

variable {L K : Type} [LinearOrder L] [Fintype L] [Fintype K]

def components (owner : K → L) (f : K → Z → Sample V → ℂ) (pos : (Fin n → S) → V → S)
    (z : Z) : Contribution :=
  let g := fun i => Network.acts owner f i z
  ⟨Cluster.connected (A.table z.1 (pos z.2) g) Finset.univ,A.allIntegrable z.1 (pos z.2) g⟩

theorem groups_agree (v : massive M h 0 0 = 1) (owner : K → L)
    (f : K → Z → Sample V → ℂ) (pos : (Fin n → S) → V → S) (z : Z)
    (r : ∀ j, regular (f j z)) :
    (A.components owner f pos z).integrable ∧
    (A.components owner f pos z).value = Network.groups owner f id pos (normal H m v) z := by
  have o (i : L) : regular (Network.acts owner f i z) :=
    regular_prod _ (g:=fun j => f j z) r
  obtain ⟨k,a⟩ := A.table_agrees v z.1 (pos z.2) o
  exact ⟨k,congrArg (fun tab => Cluster.connected tab Finset.univ) a⟩

def coefficient (P : Depth) : Diagram n → Z → Contribution
  | .onsite σ W =>
    let G := Layout.graph id σ
    A.components G.tag (G.hop P W)
      (fun x i => (1/2:ℝ) • (anchor x i + anchor x (G.dst i)))
  | .mixed s t w k c =>
    let G := Layout.graph s t
    A.components G.owns (G.factor P w k c) anchor

theorem coefficient_eq (v : massive M h 0 0 = 1) (P : Depth) (d : Diagram n) (z : Z) :
    (A.coefficient P d z).integrable ∧
    (A.coefficient P d z).value = Diagram.term P (normal H m v) d z := by
  cases d with
  | onsite σ W =>
    let G := Layout.graph id σ
    apply A.groups_agree v G.tag (G.hop P W)
      (fun x i => (1/2:ℝ) • (anchor x i + anchor x (G.dst i))) z
    intro j
    rw [show G.hop P W j z = _ from funext (G.factor_hop P W j z)]
    exact regular_mul ((G.heavy_tame P W j).pre fun _ : Unit => z) _
  | mixed s t w k c =>
    let G := Layout.graph s t
    apply A.groups_agree v G.owns (G.factor P w k c) anchor z
    intro j
    rw [show G.factor P w k c j z = _ from funext (G.unboost P w k c j z)]
    exact regular_mul ((G.boost_tame P w k c j).pre fun _ : Unit => z) _

include H m in
theorem connected_order (v : massive M h 0 0 = 1) (P : Depth) (T : ℝ)
    {U : Type} (s : Finset U) (G : U → Diagram n) (c : U → ℂ) :
    Extends (times T (n+1)) (fun z => ∑ i ∈ s, c i * (A.coefficient P (G i) z).value) := by
  simp_rw [fun i z => (A.coefficient_eq v P (G i) z).2]
  exact Diagram.order P (normal H m v) T s G c

end Process

end UV.LocalNormal.Spectrum
