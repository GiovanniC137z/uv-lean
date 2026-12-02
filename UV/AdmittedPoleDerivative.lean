import UV.GraphDomainResponse
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The source's separately admitted operator simple-pole realization.
The admitted data are actual differentiable root and null-vector branches
satisfying the original operator equation. Their derivative quotient is
proved by the chain and product rules; it is never supplied as admission
data. No infinite-dimensional determinant or Fredholm existence theorem is
asserted. This complements the constructed finite matrix-pole branch.
-/

noncomputable section
open Filter
open scoped Topology

namespace UV

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Differentiate an admitted actual null-vector branch. Applying the
baseline left functional cancels the derivative of the eigenvector and
proves the exact pole quotient in arbitrary compatible normed spaces. -/
theorem admitted_operator_pole_derivative
    {K D : ℂ → E →L[ℂ] E} {z : ℂ → ℂ} {q : ℂ → E} {p z' : ℂ}
    (hK : DifferentiableAt ℂ K p) (hD : DifferentiableAt ℂ D p)
    (hz : HasDerivAt z z' 0) (hq : DifferentiableAt ℂ q 0)
    (hz0 : z 0 = p) {v : E} (hq0 : q 0 = v)
    (hroot : ∀ᶠ l in 𝓝 (0 : ℂ), (K (z l) + l • D (z l)) (q l) = 0)
    (W : E →L[ℂ] ℂ) (hW : ∀ x : E, W (K p x) = 0)
    (hd : W (deriv K p v) ≠ 0) :
    z' = responsePoleDerivative W v (W (deriv K p v)) (D p) := by
  have hkz : HasDerivAt (fun l => K (z l)) (z' • deriv K p) 0 :=
    hK.hasDerivAt.scomp_of_eq 0 hz hz0.symm
  have hdz : HasDerivAt (fun l => D (z l)) (z' • deriv D p) 0 :=
    hD.hasDerivAt.scomp_of_eq 0 hz hz0.symm
  have hA : HasDerivAt (fun l : ℂ => K (z l) + l • D (z l))
      (z' • deriv K p + D p) 0 := by
    simpa only [hz0, id_eq, one_smul, zero_smul, add_zero, zero_add] using
      hkz.add ((hasDerivAt_id (0 : ℂ)).smul hdz)
  have hvector := hA.clm_apply hq.hasDerivAt
  have hscalar := W.hasFDerivAt.comp_hasDerivAt 0 hvector
  have hconstant : HasDerivAt
      (fun l : ℂ => W ((K (z l) + l • D (z l)) (q l))) 0 0 := by
    apply (hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq
    filter_upwards [hroot] with l hl
    rw [hl, map_zero]
  have heq := hscalar.unique hconstant
  simp only [hz0, hq0, zero_smul, add_zero, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, map_add, map_smul, hW, smul_eq_mul] at heq
  unfold responsePoleDerivative
  apply (eq_div_iff hd).mpr
  linear_combination heq

/-- The quantitative error bound is for actual root derivatives in two
admitted operator families. The norm of the left functional is retained
exactly, so represented physical adjoints use their own compatible norm. -/
theorem admitted_operator_actual_rate_error
    {K DX DY : ℂ → E →L[ℂ] E} {zX zY : ℂ → ℂ} {qX qY : ℂ → E}
    {p x' y' : ℂ} {v : E}
    (hK : DifferentiableAt ℂ K p) (hDX : DifferentiableAt ℂ DX p)
    (hDY : DifferentiableAt ℂ DY p)
    (hzX : HasDerivAt zX x' 0) (hzY : HasDerivAt zY y' 0)
    (hqX : DifferentiableAt ℂ qX 0) (hqY : DifferentiableAt ℂ qY 0)
    (hX0 : zX 0 = p) (hY0 : zY 0 = p) (hqX0 : qX 0 = v) (hqY0 : qY 0 = v)
    (hXroot : ∀ᶠ l in 𝓝 (0 : ℂ), (K (zX l) + l • DX (zX l)) (qX l) = 0)
    (hYroot : ∀ᶠ l in 𝓝 (0 : ℂ), (K (zY l) + l • DY (zY l)) (qY l) = 0)
    (W : E →L[ℂ] ℂ) (hW : ∀ x : E, W (K p x) = 0)
    (hd : W (deriv K p v) ≠ 0) :
    |(-2 * x'.im) - (-2 * y'.im)| ≤
      2 * (‖W‖ * ‖v‖ / ‖W (deriv K p v)‖) * ‖DX p - DY p‖ := by
  rw [admitted_operator_pole_derivative hK hDX hzX hqX hX0 hqX0 hXroot W hW hd,
    admitted_operator_pole_derivative hK hDY hzY hqY hY0 hqY0 hYroot W hW hd]
  exact response_pole_rate_error W v hd _ _

/-- Full a posteriori Schur transfer to actual root-derivative rates for
the source's separately admitted operator branch. The electromagnetic
graph domain and physical space may differ. The admitted branch equations
are pointwise operator equations, not a presumed derivative formula. -/
theorem graph_domain_admitted_actual_pole_rate_error
    {Dom H : Type*} [NormedAddCommGroup Dom] [NormedSpace ℂ Dom] [CompleteSpace Dom]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (A : Dom →L[ℂ] H) (RY : H ≃L[ℂ] Dom)
    (hA : A = RY.symm.toContinuousLinearMap) (δ : Dom →L[ℂ] H)
    {B ε : ℝ} (hB : ‖RY.toContinuousLinearMap‖ ≤ B) (hε : ‖δ‖ ≤ ε)
    (hmargin : B * ε < 1) (D0 : H →L[ℂ] Dom)
    (U : Dom →L[ℂ] E) (V : E →L[ℂ] H)
    {K DX DY : ℂ → E →L[ℂ] E} {zX zY : ℂ → ℂ} {qX qY : ℂ → E}
    {p x' y' : ℂ} {v : E}
    (hDX0 : DX p = -U.comp (((A - δ).inverse - D0).comp V))
    (hDY0 : DY p = -U.comp ((RY.toContinuousLinearMap - D0).comp V))
    (hK : DifferentiableAt ℂ K p) (hDX : DifferentiableAt ℂ DX p)
    (hDY : DifferentiableAt ℂ DY p)
    (hzX : HasDerivAt zX x' 0) (hzY : HasDerivAt zY y' 0)
    (hqX : DifferentiableAt ℂ qX 0) (hqY : DifferentiableAt ℂ qY 0)
    (hX0 : zX 0 = p) (hY0 : zY 0 = p) (hqX0 : qX 0 = v) (hqY0 : qY 0 = v)
    (hXroot : ∀ᶠ l in 𝓝 (0 : ℂ), (K (zX l) + l • DX (zX l)) (qX l) = 0)
    (hYroot : ∀ᶠ l in 𝓝 (0 : ℂ), (K (zY l) + l • DY (zY l)) (qY l) = 0)
    (W : E →L[ℂ] ℂ) (hW : ∀ x : E, W (K p x) = 0)
    (hd : W (deriv K p v) ≠ 0) :
    (A - δ).IsInvertible ∧ ‖(A - δ).inverse‖ ≤ B / (1 - B * ε) ∧
      ‖DX p - DY p‖ ≤ ‖U‖ * ‖V‖ * B ^ 2 * ε / (1 - B * ε) ∧
      |(-2 * x'.im) - (-2 * y'.im)| ≤
        2 * (‖W‖ * ‖v‖ / ‖W (deriv K p v)‖) *
          (‖U‖ * ‖V‖ * B ^ 2 * ε / (1 - B * ε)) := by
  have hx := admitted_operator_pole_derivative hK hDX hzX hqX hX0 hqX0 hXroot W hW hd
  have hy := admitted_operator_pole_derivative hK hDY hzY hqY hY0 hqY0 hYroot W hW hd
  have hs := graph_domain_aposteriori_schur_rate A RY hA δ hB hε hmargin D0 U V W v
    (W (deriv K p v)) hd
  rw [← hDX0, ← hDY0] at hs
  rw [hx, hy]
  exact hs

end UV
