import UV.TrialVertex
import UV.CliffordContact

/-! Constant fields on a flat chart. Each Fourier block has its own
Cauchy circle. Equality of the resulting functions of the background
transports both derivatives without assuming the momentum-shift law. -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology RealInnerProductSpace
namespace UV.SectorPlane.Trial

section
open scoped Matrix.Norms.Operator

def block (a M m e : ℝ) (k B : DiracMomentum) : DiracMatrix :=
  let L : ℂ := (‖k+e • B‖^2:ℝ)
  let D := connection (free (fun _ : Unit => k)) (uniform Unit B) e
  Matrix.of fun i j =>
    dressed L (M^2/2) (profile a M) (spin Unit) m D ((),i) ((),j)

theorem block_eq (a m e : ℝ) {M : ℝ} (hM : 0 < M) (k : DiracMomentum) :
    block a M m e k = constantBackgroundDiracSymbol a M m e k := by
  funext B
  let p := fun _ : Unit => k + e • B
  let L : ℂ := (‖k+e • B‖^2:ℝ)
  have hd : ∀ i, freq p i ∈ ball L (M^2/2) := by
    intro i
    exact mem_ball_self (by positivity : 0 < M^2/2)
  have hf : AnalyticOnNhd ℂ (profile a M) (closedBall L (M^2/2)) := by
    intro z hz
    apply analytic_profile
    rw [mem_closedBall,dist_eq_norm] at hz
    have h := (abs_le.mp ((Complex.abs_re_le_norm _).trans hz)).1
    rw [Complex.sub_re,show L.re = ‖k+e • B‖^2 from Complex.ofReal_re _] at h
    nlinarith [sq_nonneg ‖k+e • B‖]
  ext i j
  simp only [block,Matrix.of_apply,constant_shift]
  exact (free_action a M m (by positivity) hd hf () () i j).trans (if_pos rfl)

end

open scoped Matrix.Norms.Elementwise

def blockFirst (a M m e : ℝ) (k : DiracMomentum) (μ : Fin 4) :=
  deriv (fun r : ℝ => block a M m e k (r • EuclideanSpace.single μ 1)) 0

def blockSecond (a M m e : ℝ) (k : DiracMomentum) (μ ν : Fin 4) :=
  deriv (fun t : ℝ => deriv (fun r : ℝ => block a M m e k
    (t • EuclideanSpace.single ν 1 + r • EuclideanSpace.single μ 1)) 0) 0

def blockTensor (a M m e : ℝ) (k : DiracMomentum) (μ ν : Fin 4) :=
  let S := dressedDiracPropagator a M m k
  Matrix.trace (blockSecond a M m e k μ ν * S -
    (blockFirst a M m e k μ * S) * (blockFirst a M m e k ν * S))

theorem block_tensor (a m e : ℝ) {M : ℝ} (hM : 0 < M) (k : DiracMomentum) :
    blockTensor a M m e k = actionGeneratedContactTensor a M m e k := by
  funext μ ν
  simp only [blockTensor,blockSecond,blockFirst,block_eq a m e hM]
  rfl

theorem block_obstruction {a M m e : ℝ} (ha : 0 < a) (hM : 0 < M)
    (hm : 0 < m) (he : e ≠ 0) :
    ∃ μ, ¬ Integrable (fun k : DiracMomentum => blockTensor a M m e k μ μ) := by
  simp_rw [block_tensor a m e hM]
  exact actionGeneratedContactTensor_exists_nonintegrable_component ha hM hm he

end UV.SectorPlane.Trial
