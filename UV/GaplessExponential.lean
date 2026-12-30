import UV.GaplessCriterion

/-! A positive-depth transfer detects every first-order matrix variation, including at a repeated eigenvalue. This is a local result at a self-adjoint base matrix. -/

noncomputable section
open Real Set Filter MeasureTheory
open Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder ComplexConjugate
namespace UV.VariationFinish
variable {ι : Type*} [Fintype ι] [DecidableEq ι]



theorem mixed_ne (a b : ℝ) {r : ℝ} (hr : 0 < r) : mixed a b r ≠ 0 := by
  by_cases h : a=b
  · rw [h,mixed_same]
    positivity
  intro e
  have he := mixed_id a b r
  rw [e,mul_zero,eq_comm,sub_eq_zero,Real.exp_eq_exp] at he
  exact h (mul_left_cancel₀ (neg_ne_zero.mpr hr.ne') he.symm)

theorem insertion_diag_kernel (y : ι → ℝ) {r : ℝ} (hr : 0 < r)
    (V : MatrixC ι) (h : insertion (diag y) (diag y) V r = 0) : V=0 := by
  ext i j
  have e := congrArg (fun B : MatrixC ι => B i j) h
  simp only [entry_insertion,heat_diag,Matrix.zero_apply] at e
  simp only [diag,mul_diagonal,diagonal_mul] at e
  have he (v : ℝ) :
      (exp (-(r-v)*y i) : ℂ)*V i j*(exp (-v*y j) : ℂ) =
      ((exp (-(r-v)*y i)*exp (-v*y j) : ℝ):ℂ)*V i j := by push_cast; ring
  simp_rw [he] at e
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_ofReal] at e
  exact (mul_eq_zero.mp e).resolve_left (Complex.ofReal_ne_zero.mpr (mixed_ne (y i) (y j) hr))

theorem heat_strict (X : MatrixC ι) (r : ℝ) :
    ∃ D : MatrixC ι →L[ℝ] MatrixC ι,
    HasStrictFDerivAt (fun A => heat A r) D X ∧
      ∀ V, D V = -insertion X X V r := by
  have hs := (hasStrictFDerivAt_id (𝕜:=ℝ) X).const_smul (-r)
  have h := (NormedSpace.exp_analytic (𝕂:=ℝ) ((-r) • X)).hasStrictFDerivAt.comp X hs
  refine ⟨_,h,fun V => ?_⟩
  let c := fun u : ℝ => X+u • V
  have hc : HasDerivAt c V 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const V).const_add X
  have e : c 0 = X := by simp [c]
  have h1 := duhamel hc r
  rw [e] at h1
  have h2 := h.hasFDerivAt
  rw [←e] at h2
  simpa only [e] using (h2.comp_hasDerivAt _ hc).unique h1

theorem transfer_iff_root {A : ℝ → MatrixC ι} {t : ℝ} {y : ι → ℝ}
    (ha : ContinuousAt A t) (hd : A t=diag y) {r : ℝ} (hr : 0 < r) (M : ℝ) :
    DifferentiableAt ℝ (fun z => heat (shift M (A z)) r) t ↔ DifferentiableAt ℝ A t := by
  constructor
  · intro hp
    let B := fun z => shift M (A z)
    have hb : ContinuousAt B t := ha.sub continuousAt_const
    have he : B t = diag (fun i => y i - M) := by
      dsimp only [B]
      rw [shift,hd,diag,← Matrix.diagonal_one,← diagonal_smul,diagonal_sub]
      simp [diag,Complex.real_smul]
    obtain ⟨D,hD,hv⟩ := heat_strict (B t) r
    have h : DifferentiableAt ℝ B t := by
      refine inverse_path hb hD (fun V hz => ?_) hp
      rw [hv,neg_eq_zero,he] at hz
      exact insertion_diag_kernel _ hr V hz
    simpa only [B,shift,sub_add_cancel] using h.add_const (M • (1 : MatrixC ι))
  intro h
  exact (duhamel (h.hasDerivAt.sub_const (M • (1 : MatrixC ι))) r).differentiableAt

end UV.VariationFinish
