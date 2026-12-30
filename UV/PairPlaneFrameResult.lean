import UV.PairPlaneFrameProper
import UV.PairPlaneFrameUniform

/-! Uniform coefficientwise massless pole for the proper-diagram prescription, with the original routing and without a scalarization of the transverse block. No convergence of the formal series is used. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.PairPlane.Diagonal.Screen

set_option maxHeartbeats 1500000

open UV.SectorPlane
local notation "Q" => OSFourSpace

open scoped Matrix.Norms.L2Operator
variable {d : ℕ} (T : Momentum →ₗᵢ[ℝ] Y d) {L : ℝ} (hL : 0<L)
    (N : ℕ → ℕ) (G : ∀ n,Fin (N n) → Diagram)
    (c : ∀ n,Fin 3 → Fin 3 → Fin (N n) → ℂ)

def graphs (W : Moving) (n : ℕ) (r : ℝ) (e : Direction) : Mat :=
  Matrix.of (fun i j => sumGraphs T hL e (W.axes e).pol N G c n i j r)

theorem uniform_photon_pole (W : Moving) :
    ∃ F : ℕ → Response Direction,
      (∀ n r e, graphs T hL N G c W n r e = (r:ℂ)^2 • readMatrix (F n) r e) ∧
      (∀ n, TendstoUniformly (fun r : ℝ => fun z : Trial =>
        W.test z (graphs T hL N G c W n r z.1) / (r:ℂ)^2)
          (fun z => W.test z (readMatrix (F n) 0 z.1)) (𝓝[>] 0)) ∧
      series F * resolvent F = 1 ∧ resolvent F * series F = 1 ∧
      (∀ n, TendstoUniformly (fun r : ℝ => fun z : Trial =>
        (r:ℂ)^2 * W.test z (poleMatrix (slice F z.1) n r))
          (fun z => W.test z (readMatrix (residue F n) 0 z.1)) (𝓝[>] 0)) ∧
      TendstoUniformly (fun r : ℝ => fun z : Trial =>
        (r:ℂ)^2 * W.test z (poleMatrix (slice F z.1) 0 r))
          (fun z => (projectionT z.2.1 z.2.2 z.1.val : ℂ)) (𝓝[>] 0) := by
  obtain ⟨F,hF⟩ := matrix_joint T hL N G c (e:=id) (p:=fun e => (W.axes e).pol)
    continuous_id W.cont
  have eq (n r e) : graphs T hL N G c W n r e = (r:ℂ)^2 • readMatrix (F n) r e := by
    ext i j
    exact hF n i j r e
  refine ⟨F,eq,fun n => ?_,(inverse F).1,(inverse F).2.1,W.uniform_tensor F,W.uniform_tree F⟩
  letI := sphere_compact
  refine uniform_divided (W.tested (F n))
    (fun r z => W.test z (graphs T hL N G c W n r z.1)) (fun r z => ?_)
  dsimp only
  rw [eq,←W.test_scale]
  rfl

theorem unit_polarizations (e : Direction) :
    Orthonormal ℝ (fun i => ((globalAxes.axes e).pol i).val) ∧
      (∀ i, ⟪e.val,((globalAxes.axes e).pol i).val⟫ = 0) := by
  refine ⟨?_,(globalAxes.axes e).kill⟩
  exact orthonormal_iff_ite.mpr ((globalAxes.axes e).pair)

end UV.PairPlane.Diagonal.Screen
