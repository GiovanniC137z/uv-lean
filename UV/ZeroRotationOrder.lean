import UV.ZeroRotationBox

/-! An arbitrary finite electric order, with each graph carrying its own number of chords and its own first-variation choices. Each independent sum carries the factor (2πR)⁻⁴, exactly as in the continuum comparison. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMarks.Soft
open UV.MarkedRay UV.RelativeSoft UV.FurtherCurvatureShell UV.HeatLinkMarks.HeatSewing
open scoped Classical Topology Matrix.Norms.L2Operator RealInnerProductSpace
namespace UV.HeatRotation

set_option maxHeartbeats 1600000

open UV.EuclideanLattice

structure ProperGraph where
  vertices : ℕ
  chords : ℕ
  trees : ℕ
  graph : HeatSewing chords trees (Fin vertices) (Fin 2)
  first : ∀ v,Fin (graph.r v)
  T : Fin trees → Chord chords →L[ℝ] K
  transfer : Fin trees → K →L[ℝ] K
  proper : ∀ i,T i≠0
  isotropic : Isotropic T
  conserves : ∀ p : K,graph.Conserves ![p,-p] (HeatSewing.route T (fun i => transfer i p))
  lattice : ∀ (d : ℝ),0<d → ∀ (n : Index 4) (j : Modes chords) i,
    ∃ b, T i (grid d j)+transfer i (gridPoint d n)=gridPoint d b
  weight : ℂ

variable {m a : ℝ} (hm : 0<m) (ha : 0<a) (e : ℝ)
  {k : ℕ → K} {d : ℕ → ℝ} {ι : Type*} [Fintype ι]

def normalization (P : ProperGraph) : ℂ :=
  P.weight * (((2*π:ℝ)^4:ℂ)⁻¹)^P.chords

def electric (P : ProperGraph) (a m e d : ℝ) (B : Motion) (i j : Fin 4) (k : K) :=
  normalization P * torusTensor P.graph a m e d B i j k
    (HeatSewing.route P.T (fun x => P.transfer x k)) P.first

def continuousElectric (P : ProperGraph) (a m e : ℝ) (n : ℕ) :=
  normalization P * tensor P.graph a m e basic 1 1 (testRay (osAxis 0) n) P.T 0

theorem routing_of_box (P : ProperGraph) (v : UnitVector K)
    (hk : Approach v k) (hd : Mesh k d) :
    Routing P.graph k d P.T (fun n i => P.transfer i (k n)) := by
  refine ⟨P.proper,P.isotropic,?_,fun _ => P.conserves _,?_⟩
  · apply tendsto_pi_nhds.mpr
    intro i
    simpa only [map_zero,Pi.zero_apply,Function.comp_def] using
      (P.transfer i).continuous.continuousAt.tendsto.comp hk.soft
  · intro n j i
    obtain ⟨b,hb⟩ := hd.point n
    rw [hb]
    exact P.lattice (d n) (hd.pos n) b j i

include hm ha

theorem soft_order (P : ι → ProperGraph) :
    ∃ c : ℂ,
      Tendsto (fun n => ∑ l,continuousElectric (P l) a m e n) atTop (𝓝 c) ∧
      ∀ (v : UnitVector K) (B : Motion),frameUnit B 0=v →
        ∀ (k : ℕ → K) (d : ℕ → ℝ), Approach v k → Mesh k d →
          ∀ i j : Fin 4, i≠0 → j≠0 →
            Tendsto (fun n => ∑ l,electric (P l) a m e (d n) B i j (k n)) atTop
              (𝓝 ((wilsonTransverseEntry (frameUnit B i) (frameUnit B j) v.val:ℂ)*c)) := by
  choose C H using fun l => scalar_exists (P l).graph hm ha e (P l).proper
  refine ⟨∑ l,normalization (P l)*C l,?_,?_⟩
  · apply tendsto_finset_sum
    intro l _
    exact (show Tendsto _ _ _ from H l).const_mul _
  intro v B hv k d hk hd i j hi hj
  subst v
  rw [Finset.mul_sum]
  apply tendsto_finset_sum
  intro l _
  rw [mul_left_comm]
  exact (torus_transverse (P l).graph hm ha e (H l) (P l).first B i j hi hj hk hd
    (routing_of_box (P l) _ hk hd)).const_mul _

end UV.HeatRotation