import UV.HeatLinkScoreTranslate

/-! Gaussian integration by parts for the ordinary determinant on a finite set of sampled coordinates. No score or variance identity is assumed. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.HeatBulk.Score

set_option maxHeartbeats 1300000

open UV.SlabPhoton
variable {n : ℕ} {V : Cube n → ℝ}
  {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → Cube n} {W : Ω → ℝ → ℝ} (m : MeasurePreserving X μ (normal n))
  (hv : BoundedLog V) (u : Cube n) (r : ∀ x t, W x t = exp (V (X x + t • u)))

structure Parts (μ : Measure Ω) (W : Ω → ℝ → ℝ) (L : Ω → ℝ) (q : ℝ) : Prop where
  first : (∫ x,iteratedDeriv 1 (W x) 0 ∂μ) = testMoment μ (fun x => W x 0) L 1
  second : (∫ x,iteratedDeriv 2 (W x) 0 ∂μ) =
    testMoment μ (fun x => W x 0) L 2 - q * ∫ x,W x 0 ∂μ
  mixed : (∫ x,L x * iteratedDeriv 1 (W x) 0 ∂μ) = ∫ x,iteratedDeriv 2 (W x) 0 ∂μ

variable [IsFiniteMeasure μ] (g : Regular μ W) (j : Integrable (fun x => probe u (X x)) μ)
include m hv r g

theorem differentiated (t : ℝ) :
    (∫ x, iteratedDeriv 1 (W x) t ∂μ) =
      factor u t * (-t*quad u) * Z V u t + factor u t * moment V u 1 t := by
  have f := g.mass_step 0 t
  simp only [iteratedDeriv_zero,mass_formula m hv u r] at f
  exact f.unique ((factor_step u t).mul (Z_step hv u t))

include j

theorem with_linear (t : ℝ) :
    (∫ x,probe u (X x)*W x t ∂μ) = ∫ x,iteratedDeriv 1 (W x) t ∂μ := by
  have y := translated_moment m hv u r 1 t
  have i := g.test_int j 0 t
  have k := g.mass_int 0 t
  simp only [iteratedDeriv_zero] at i k
  simp only [pow_one,add_mul] at y
  rw [integral_add i (k.const_mul _),integral_const_mul,mass_formula m hv u r] at y
  rw [differentiated m hv u r g]
  linarith only [y]

theorem by_parts :
    Parts μ W (fun x => probe u (X x)) (quad u) := by
  have y := g.mass_step 1 0
  have f : HasDerivAt (fun t : ℝ => -t*quad u) (-quad u) 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).neg.mul_const (quad u)
  refine ⟨?_,?_,?_⟩
  · rw [differentiated m hv u r g,at_origin m hv u r,factor_zero]
    ring
  · simp_rw [differentiated m hv u r g] at y
    have v := y.unique ((((factor_step u 0).fun_mul f).fun_mul (Z_step hv u 0)).fun_add
      ((factor_step u 0).fun_mul (moment_step hv u 1 0)))
    rw [at_origin m hv u r,mass_formula m hv u r,factor_zero]
    rw [factor_zero] at v
    linarith only [v]
  have w := g.test_step j 0 0
  simp only [iteratedDeriv_zero,with_linear m hv u r g j] at w
  exact w.unique y


end UV.HeatBulk.Score
