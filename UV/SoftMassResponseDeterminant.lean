import UV.SoftMassResponse
import UV.ContinuationSectorPlane
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! The affine first-order transverse field has no two-photon contact.
Unfold one ordered Fourier pair k,k+Q into the normalized determinant
of its two spin blocks. The derivative is taken for the complex log
near the identity before integrating over the routed momentum. -/
noncomputable section
namespace UV.SoftMass
open MeasureTheory Filter Set Matrix Real
open scoped Topology RealInnerProductSpace

section Blocks
variable {κ : Type} [Fintype κ] [DecidableEq κ]
private theorem pencil_zero (A : Matrix κ κ ℂ) :
    HasDerivAt (fun z : ℂ => (1+z • A).det) A.trace 0 := by
  let P := (1+(Polynomial.X : Polynomial ℂ) • A.map Polynomial.C).det
  have hp : ∀ z, P.eval z = (1+z • A).det := by
    intro z
    simp [P,eval_det,←smul_eq_mul_diagonal]
  have hd := P.hasDerivAt (0:ℂ)
  rw [show P.derivative.eval 0 = _ from Matrix.derivative_det_one_add_X_smul A] at hd
  simpa only [←hp] using hd

def blockLog (A B : Matrix κ κ ℂ) (s t : ℂ) :=
  -Complex.log (Matrix.fromBlocks 1 (s • A) (t • B) 1).det

theorem block_mixed (A B : Matrix κ κ ℂ) :
    deriv (fun s => deriv (blockLog A B s) 0) 0 = (A*B).trace := by
  have h (s : ℂ) : deriv (blockLog A B s) 0 = s*(A*B).trace := by
    let M := -(s • (A*B))
    have e : blockLog A B s = fun z => -Complex.log (1 + z • M).det := by
      funext z
      rw [blockLog,det_fromBlocks_one₂₂,mul_smul_comm,smul_mul_assoc]
      simp [M,sub_eq_add_neg]
    have d := (pencil_zero M).clog (by simp)
    rw [e,deriv.fun_neg,d.deriv]
    simp [M,trace_smul]
  simp_rw [h]
  simp

end Blocks

/-- The two factors are the physical Poisson readouts on the incoming
and outgoing fermion, times the minimally coupled transverse gamma. -/
def mark (L e : ℝ) (i : Fin 4) (k l : DiracMomentum) : DiracMatrix :=
  (Complex.I * e * (exp (-L*‖k‖) : ℂ) * (exp (-L*‖l‖) : ℂ)) • euclideanGamma i

def mixed (L m e : ℝ) (i : Fin 4) (Q k : DiracMomentum) : ℂ :=
  let A := freeDiracPropagator m k * mark L e i k (k+Q)
  let B := freeDiracPropagator m (k+Q) * mark L e i (k+Q) k
  deriv (fun s => deriv (blockLog A B s) 0) 0

theorem mixed_density (L m e : ℝ) (i : Fin 4) (Q k : DiracMomentum) :
    mixed L m e i Q k / ((2*π)^4:ℝ) = density L m e i Q k := by
  have ex : exp (-2*L*(‖k‖+‖k+Q‖)) = (exp (-L*‖k‖))^2*(exp (-L*‖k+Q‖))^2 := by
    rw [sq,sq,←exp_add,←exp_add,←exp_add]
    congr 1
    ring
  unfold mixed
  dsimp only
  rw [block_mixed,mark,mark,mul_smul_comm,mul_smul_comm,smul_mul_smul,trace_smul,
    smul_eq_mul,density,vertexTrace,ex]
  push_cast
  simp only [mul_assoc]
  ring_nf
  rw [Complex.I_sq]
  ring

def response (L m e : ℝ) (i : Fin 4) (Q : DiracMomentum) :=
  ∫ k, mixed L m e i Q k / ((2*π)^4:ℝ)

theorem response_eq (L m e : ℝ) (i : Fin 4) (Q : DiracMomentum) :
    response L m e i Q = transverse L m e i Q := by
  simp only [response,mixed_density,transverse]

def unitAxis (i : Fin 4) : UV.SectorPlane.UnitVector DiracMomentum :=
  ⟨EuclideanSpace.single i (1:ℝ),by simp⟩

theorem perpendicular : ⟪(unitAxis 1).val,(unitAxis 2).val⟫ = 0 := by
  simp [unitAxis,EuclideanSpace.inner_single_left,EuclideanSpace.single_apply]

theorem axial_limit {L : ℝ} (hL : 0<L) (m e : ℝ) :
    Tendsto (fun p : ℝ => response L m e 2 (p • (unitAxis 1).val)) (𝓝[≠] 0)
      (𝓝 (coefficient L m e:ℂ)) := by
  have tp : Tendsto (fun p : ℝ => p • (unitAxis 1).val) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (continuous_id'.smul (continuous_const (y := (unitAxis 1).val))).continuousWithinAt
      (s := {0}ᶜ) (x := (0:ℝ)) |>.tendsto
  simpa only [Function.comp_def,response_eq] using (soft_limit hL m e 2).comp tp

end UV.SoftMass
