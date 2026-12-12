import UV.WilsonSoftDeterminant

/-! The finite matrix subtraction after interchanging the source derivatives
with the shell averages. D is the direct trace, T the normalized first variation. -/
noncomputable section
namespace UV.ShellVariation
open MeasureTheory Real Set Filter
open scoped Topology

open Matrix
open scoped Matrix.Norms.L2Operator

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν]

theorem trace_covariance {T : Ω → Matrix ι ι ℂ} {D : Ω → ℂ}
    (hT : Integrable T ν) (h2 : Integrable (fun x => trace (T x ^ 2)) ν)
    (hD : Integrable D ν) :
    let C := ∫ x, T x ∂ν
    ((∫ x, D x ∂ν) - trace (C^2)) - (∫ x, D x - trace (T x ^ 2) ∂ν) =
      ∫ x, trace ((T x - C)^2) ∂ν := by
  intro C
  let L : Matrix ι ι ℂ →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => trace (M*C)
        map_add' := fun a b => by rw [add_mul,trace_add]
        map_smul' := fun a b => by simp }
  have he : (∫ x, trace (T x*C) ∂ν) = trace (C^2) := by
    rw [pow_two]
    exact L.integral_comp_comm hT
  have hi : Integrable (fun x => trace (T x*C)) ν := L.integrable_comp hT
  have h (x : Ω) : trace ((T x - C)^2) =
      trace (T x ^ 2) - trace (T x*C) - trace (T x*C) + trace (C^2) := by
    simp only [pow_two,sub_mul,mul_sub,trace_sub]
    rw [trace_mul_comm C (T x)]
    ring
  simp_rw [h]
  have hs : Integrable (fun x => trace (T x ^ 2) - trace (T x*C)) ν := h2.sub hi
  have hs' : Integrable (fun x => trace (T x ^ 2) - trace (T x*C) - trace (T x*C)) ν := hs.sub hi
  rw [integral_sub hD h2,integral_add hs' (integrable_const _),
    integral_sub hs hi,integral_sub h2 hi,he,integral_const]
  simp

theorem normalized_square (S U : Matrix ι ι ℂ) :
    trace ((S*U*S)^2) = trace (S^2*U*S^2*U) := by
  rw [pow_two, pow_two,← mul_assoc,← mul_assoc, trace_mul_cycle _ _ S]
  simp only [mul_assoc]

theorem hermitian_square {M : Matrix ι ι ℂ} (hm : M.IsHermitian) :
    (trace (M^2)).re = ∑ i, ∑ j, ‖M j i‖^2 := by
  rw [pow_two,← show Mᴴ*M = M*M by rw [hm.eq]]
  simp [Matrix.trace,Matrix.mul_apply,Complex.re_sum,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]

end UV.ShellVariation
