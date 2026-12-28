import UV.ParityAnalyticFourSpin
import Mathlib.Data.Matrix.Composition
import Mathlib.LinearAlgebra.Matrix.Spectrum

/-! The two traces in the Fourier section are the scalar trace
on momentum times spin. Exponentiation and the free heat operator
are invariant under this change of coordinates. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

open scoped Matrix.Norms.Operator

variable {K : Type} [Fintype K] [DecidableEq K]
abbrev Bundle (K : Type) := Matrix (K×Fin 4) (K×Fin 4) ℂ
def flatten : Modes K ≃ₐ[ℝ] Bundle K := Matrix.compAlgEquiv K (Fin 4) ℂ ℝ

theorem flatten_apply (D : Modes K) (i j : K×Fin 4) :
    flatten D i j=D i.1 j.1 i.2 j.2 := rfl

theorem flatten_cont : Continuous (flatten (K:=K)) :=
  (flatten (K:=K)).toLinearEquiv.toLinearMap.continuous_of_finiteDimensional

theorem flattened_trace (D : Modes K) :
    spinTrace D=(flatten D).trace.re := by
  change (∑ i,(D i i).trace.re)=(flatten D).trace.re
  simp only [Matrix.trace,Fintype.sum_prod_type]
  simp only [Matrix.diag_apply,flatten_apply,Complex.re_sum]

theorem flat_evolve (D : Modes K) (t : ℝ) :
    spinTrace (evolve ((-t) • (D*D)))=
      (evolve ((-t) • (flatten D*flatten D))).trace.re := by
  rw [flattened_trace,evolve,evolve,NormedSpace.map_exp ℝ flatten flatten_cont,
    map_smul,map_mul]

variable {J : Type} [Fintype J] [DecidableEq J]

theorem diagonal_sum (d : J → ℝ) (t : ℝ) :
    let B : Matrix J J ℂ := diagonal (fun i => (d i:ℂ))
    (evolve ((-t) • (B*B))).trace.re=∑ i,Real.exp (-t*(d i)^2) := by
  intro B
  rw [show B=diagonal (fun i => (d i:ℂ)) from rfl,diagonal_mul_diagonal,
    ←diagonal_smul,evolve,Matrix.exp_diagonal,Matrix.trace_diagonal,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.coe_exp,Pi.smul_apply,Complex.real_smul,NormedSpace.exp_ℝ_ℂ_eq_exp_ℂ_ℂ,
    ←Complex.exp_eq_exp_ℂ,←ofReal_mul,←ofReal_mul,←ofReal_exp,ofReal_re,pow_two]

end UV.ParityFinish
