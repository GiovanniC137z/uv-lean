import UV.ChargedDirichletElimination
import UV.ChargedDirichletLattice
import Mathlib.Topology.Instances.Matrix

/-! Normal-regulator convergence at fixed carrier cutoff and the
exponential attached to each end of the reduced vector insertion. -/

noncomputable section
open Filter Matrix Real
open UV.FurtherCurvatureShell (TorusMode)
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open scoped Matrix Topology
namespace UV.ChargedDirichlet

/-- The normal discretization can vary in dimension. At fixed carrier
cutoff its only limiting input is the readout CH⁻¹J, as in the finite
carrier prescription of the manuscript. -/
theorem regulator_limit {b l : Type*} [Fintype l] {n : ℕ → Type*}
    [∀ t, Fintype (n t)] [∀ t, DecidableEq (n t)]
    (H : ∀ t, Matrix (n t) (n t) ℂ) (J : ∀ t, Matrix (n t) b ℂ)
    (C : ∀ t, Matrix l (n t) ℂ) (V : Matrix l l ℂ) (D : Matrix b b ℂ)
    (P : Matrix l b ℂ) (hinv : ∀ t, IsUnit (H t).det)
    (hP : Tendsto (fun t => C t * (H t)⁻¹ * J t) atTop (𝓝 P)) :
    Tendsto (fun t => D - fromCols 0 (-(J t)ᴴ) *
      (hidden (H t) ((C t)ᴴ*V*C t))⁻¹ * fromRows 0 (-J t))
      atTop (𝓝 (D+Pᴴ*V*P)) := by
  have h : Continuous (fun Q : Matrix l b ℂ => D+Qᴴ*V*Q) :=
    continuous_const.add ((continuous_id.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul continuous_id)
  simpa only [induced_boundary _ _ _ _ _ (hinv _),Function.comp_def] using (h.tendsto P).comp hP

def normalReadout {ι : Type*} [DecidableEq ι] (k : ι → TorusMode) (L : ℝ) : Matrix ι ι ℂ :=
  diagonal fun i => (exp (-L*latticeFrequency (k i)) : ℂ)

/-- Exact entry for arbitrary carrier and spin labels: the exponent
uses both the incoming and outgoing four-momenta. -/
theorem vector_vertex {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ι → TorusMode) (L : ℝ) (V : Matrix ι ι ℂ) (i j : ι) :
    ((normalReadout k L)ᴴ*V*normalReadout k L) i j =
      (exp (-L*(latticeFrequency (k i)+latticeFrequency (k j))):ℂ) * V i j := by
  simp only [normalReadout,diagonal_conjTranspose,mul_diagonal,diagonal_mul,Pi.star_apply,Complex.star_def,Complex.conj_ofReal]
  rw [mul_add,Real.exp_add,Complex.ofReal_mul]
  ring

end UV.ChargedDirichlet
