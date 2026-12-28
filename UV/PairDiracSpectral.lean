import UV.PairDiracDecay
import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Finite Hermitian sections with the actual spin operator norm.
All resolvents use the same source-dependent Dirac matrix. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open Matrix
open scoped Matrix.Norms.L2Operator
abbrev Mat (J : Type) := Matrix J J ℂ
variable {J : Type} [Fintype J] [DecidableEq J]
    {B : Mat J} (h : IsHermitian B)

def rotation : (Mat J)ˣ :=
  ⟨h.eigenvectorUnitary,star (h.eigenvectorUnitary:Mat J),
    h.eigenvectorUnitary.property.2,h.eigenvectorUnitary.property.1⟩

def diagMap (f : J → ℂ) : Mat J :=
  (rotation h).val * diagonal f * ((rotation h)⁻¹).val

theorem diag_one : diagMap h (fun _ => 1)=1 := by
  rw [diagMap,diagonal_one,mul_one,Units.mul_inv]

theorem diag_mul (f g : J → ℂ) :
    diagMap h f*diagMap h g=diagMap h (fun i => f i*g i) := by
  simp only [diagMap,←Matrix.mul_assoc,Units.inv_mul_cancel_right]
  rw [Matrix.mul_assoc _ (diagonal f),diagonal_mul_diagonal]

theorem diag_smul (f : J → ℂ) (a : ℂ) :
    a • diagMap h f=diagMap h (fun i => a*f i) := by
  change _ = diagMap h (a • f)
  rw [diagMap,diagMap,diagonal_smul,mul_smul_comm,smul_mul_assoc]

theorem diag_sub (f g : J → ℂ) :
    diagMap h f-diagMap h g=diagMap h (fun i => f i-g i) := by
  change _ = diagMap h (f-g)
  rw [diagMap,diagMap,diagMap,←diagonal_sub,mul_sub,sub_mul]

theorem diag_matrix : B=diagMap h (fun i => ↑(h.eigenvalues i)) := h.spectral_theorem

def blockGap (z : Line) (B : Mat J) := param z • (1 : Mat J)-B
def blockR (z : Line) (B : Mat J) := (blockGap z B)⁻¹

theorem block_gap_diag (z : Line) :
    blockGap z B=diagMap h (fun i => param z-↑(h.eigenvalues i)) := by
  rw [blockGap,←diag_one h,diag_smul]
  conv_lhs => rhs;rw [diag_matrix h]
  rw [diag_sub]
  simp only [mul_one]

theorem block_right (z : Line) : blockGap z B*
    diagMap h (fun i => (param z-↑(h.eigenvalues i))⁻¹)=1 := by
  rw [block_gap_diag h,diag_mul]
  simp only [param,mul_inv_cancel₀ (no_zero _ _ _),diag_one]

theorem block_diag (z : Line) :
    blockR z B=diagMap h (fun i => (param z-↑(h.eigenvalues i))⁻¹) :=
  Matrix.inv_eq_right_inv (block_right h z)

include h
theorem block_id (z : Line) : blockGap z B*blockR z B=1 := by
  rw [block_diag h,block_right]

theorem block_id' (z : Line) : blockR z B*blockGap z B=1 :=
  Matrix.mul_eq_one_comm.mp (block_id h z)

end UV.PairPlane.Diagonal
