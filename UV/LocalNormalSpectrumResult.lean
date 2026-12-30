import UV.LocalNormalSpectrumConversion
import UV.LocalNormalResult

/-! Realize all the free normal measurements on one probability space. The choice precedes region, time, coupling, perturbative order and diagram. The canonical matter representations in the Hamiltonian theorem remain separate hypotheses. -/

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

theorem common_process (H : Packet h) (m : 0 < M) (v : massive M h 0 0 = 1) :
    ∃ (I : Type) (_ : Countable I) (b : HilbertBasis I ℝ Ambient) (A : Process H m b),
      (∀ z, MeasurePreserving (fun u => A.X (z,u)) (white I) (gaussianReal 0 1)) ∧
      (∀ (J : Type) [Fintype J] [DecidableEq J] (t : J → ℝ) (x : J → S),
        MeasurePreserving (A.readings t x) (white I) (law ((normal H m v).cov t x))) ∧
      (∀ P : Depth, P.δ < 3/5 → ∀ a : ℝ, 0 < a →
        ∃ K : ℝ, 0 ≤ K ∧ ∀ (t : ℝ) (D : Region),
          Integrable (fun u => exp (a*(A.sectionAt t).Q D P u)) (white I) ∧
          1 ≤ (∫ u, exp (a*(A.sectionAt t).Q D P u) ∂white I) ∧
          log (∫ u, exp (a*(A.sectionAt t).Q D P u) ∂white I) ≤ K*D.V) ∧
      (∀ (P : Depth) (T : ℝ) {n : ℕ} {J : Type} (s : Finset J) (G : J → Diagram n) (c : J → ℂ),
        Extends (times T (n+1)) (fun z => ∑ i ∈ s, c i * (A.coefficient P (G i) z).value)) ∧
      (∀ {P : Depth} {pol : UV.Conversion.Polarization} {n l : ℕ}
          (W : Cluster.Wick P pol n l) (T : ℝ),
        Integrable (A.conversionTerm W) (((times T n).prod volume).prod volume) ∧
        (∫ z, A.conversionTerm W z ∂((times T n).prod volume).prod volume) =
          ∫ y, W.tested (normal H m v) y ∂(times T n).prod volume) := by
  obtain ⟨_,b,_⟩ := exists_hilbertBasis ℝ Ambient
  obtain ⟨A⟩ := has_process H m b
  exact ⟨_,countable_ambient b,b,A,A.marginal v,fun _ _ _ => A.finite_law v,
    fun P d _ a => A.uniform_cost v P d a,
    fun P T {_ _} s G c => A.connected_order v P T s G c,
    fun {_ _ _ _} W T => A.conversion_order v W T⟩

theorem radial_normalization (H : Packet h) (m : 0 < M)
    (radial : ∀ x y : S, ‖x‖ = ‖y‖ → h x = h y) {x : S} (p : h x ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ Packet (fun z => c*h z) ∧
      (∀ y z : S, ‖y‖ = ‖z‖ → c*h y = c*h z) ∧
      massive M (fun z => c*h z) 0 0 = 1 := by
  obtain ⟨c,a,f,g⟩ := normalized H m p
  exact ⟨c,a,f,fun y z e => congrArg (c * ·) (radial y z e),g⟩

end UV.LocalNormal.Spectrum
