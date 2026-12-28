import UV.ZeroRotationOrder
import UV.ZeroRotationRoute

/-! Continuous then soft, or jointly soft on a sequence of tori. Both limits now use the actual external transfer on every tree line. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMarks.Soft
open UV.MarkedRay UV.RelativeSoft UV.FurtherCurvatureShell UV.HeatLinkMarks.HeatSewing
open scoped Classical Topology Matrix.Norms.L2Operator RealInnerProductSpace
namespace UV.HeatRotation

set_option maxHeartbeats 1600000

open UV.EuclideanLattice

def physical (P : ProperGraph) (a m e : ℝ) (B : Motion) (i j : Fin 4) (k : K) :=
  normalization P * tensor P.graph a m e B i j k P.T (fun x => P.transfer x k)

variable {m a : ℝ} (hm : 0<m) (ha : 0<a) (e : ℝ) {ι : Type*} [Fintype ι]

include hm ha

theorem torus_soft (P : ι → ProperGraph) :
    ∃ c : ℂ,∀ (v : UnitVector K) (B : Motion),frameUnit B 0=v →
      ∀ (k : ℕ → K), Approach v k →
        ∀ i j : Fin 4, i≠0 → j≠0 →
          let y := (wilsonTransverseEntry (frameUnit B i) (frameUnit B j) v.val:ℂ)*c
          Tendsto (fun n => ∑ l,physical (P l) a m e B i j (k n)) atTop (𝓝 y) ∧
          ∀ d : ℕ → ℝ, Mesh k d →
            Tendsto (fun n => ∑ l,electric (P l) a m e (d n) B i j (k n)) atTop (𝓝 y) := by
  choose C H using fun l => scalar_exists (P l).graph hm ha e (P l).proper
  refine ⟨∑ l,normalization (P l)*C l,?_⟩
  intro v B hv k hk i j hi hj
  subst v
  dsimp only
  rw [Finset.mul_sum]
  constructor
  · apply tendsto_finset_sum
    intro l _
    rw [mul_left_comm]
    have ht : Tendsto (fun n x => (P l).transfer x (k n)) atTop (𝓝 0) := by
      apply tendsto_pi_nhds.mpr
      intro x
      simpa only [map_zero,Pi.zero_apply,Function.comp_def] using
        ((P l).transfer x).continuous.continuousAt.tendsto.comp hk.soft
    exact (continuum_transverse (P l).graph hm ha e (P l).proper (P l).isotropic (H l)
      B i j hi hj k hk _ ht).const_mul _
  · intro d hd
    apply tendsto_finset_sum
    intro l _
    rw [mul_left_comm]
    exact (torus_transverse (P l).graph hm ha e (H l) (P l).first B i j hi hj hk hd
      (routing_of_box (P l) _ hk hd)).const_mul _

end UV.HeatRotation