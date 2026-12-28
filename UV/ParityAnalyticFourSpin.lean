import UV.ParityAnalyticHessian
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Finite Fourier sections with four spin components at each
momentum. No commutation of spin matrices is used to cycle a trace. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

open scoped Matrix.Norms.Operator
abbrev Fiber := Matrix (Fin 4) (Fin 4) ℂ
abbrev Modes (K : Type) := Matrix K K Fiber
variable {K : Type} [Fintype K]

def scalarTrace : Fiber →L[ℝ] ℝ where
  toFun B := B.trace.re
  map_add' B C := by simp
  map_smul' r B := by simp
  cont := by simp only [Matrix.trace,Matrix.diag_apply];fun_prop

def spinTrace : Modes K →L[ℝ] ℝ where
  toFun B := ∑ i,scalarTrace (B i i)
  map_add' B C := by simp [Finset.sum_add_distrib]
  map_smul' r B := by simp [Finset.mul_sum]
  cont := by fun_prop

theorem spin_cyclic (B C : Modes K) : spinTrace (B*C)=spinTrace (C*B) := by
  change (∑ i,scalarTrace ((B*C) i i))=(∑ j,scalarTrace ((C*B) j j))
  simp only [Matrix.mul_apply,map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
    congrArg Complex.re (Matrix.trace_mul_comm (B i j) (C j i))

theorem evolve_scalar (r : ℝ) : evolve (r • (1 : Fiber))=Real.exp r • (1 : Fiber) := by
  simp only [evolve,←Algebra.algebraMap_eq_smul_one,Real.exp_eq_exp_ℝ]
  exact (NormedSpace.algebraMap_exp_comm (𝕂:=ℝ) (𝔸:=Fiber) r).symm

variable [DecidableEq K]
def thermalDiag (w : K → ℝ) : Modes K := diagonal (fun i => w i • (1:Fiber))

theorem diagonal_flow (w : K → ℝ) (s : ℝ) :
    evolve (s • thermalDiag w)=thermalDiag (fun i => Real.exp (s*w i)) := by
  rw [thermalDiag,evolve,←diagonal_smul,Matrix.exp_diagonal,thermalDiag]
  congr 1
  funext i
  rw [Pi.coe_exp,Pi.smul_apply,smul_smul]
  exact evolve_scalar _

theorem diagonal_right (B : Modes K) (w : K → ℝ) (i j : K) :
    (B*thermalDiag w) i j=w j • B i j := by
  rw [thermalDiag,Matrix.mul_diagonal,mul_smul_comm,mul_one]

theorem diagonal_left (w : K → ℝ) (B : Modes K) (i j : K) :
    (thermalDiag w*B) i j=w i • B i j := by
  rw [thermalDiag,Matrix.diagonal_mul,smul_mul_assoc,one_mul]

end UV.ParityFinish
