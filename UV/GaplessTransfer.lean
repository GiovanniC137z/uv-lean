import UV.GaplessExpansion
import UV.GaplessCross

/-! Exact Sylvester and Duhamel formulas through a zero mode with a differentiable nonnegative root. No inverse of the kernel block is taken. -/

noncomputable section
open Real Set Filter MeasureTheory
open Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder ComplexConjugate
namespace UV.VariationFinish
variable {ι : Type*} [Fintype ι] [DecidableEq ι]



theorem finite_gapless_sylvester {y : ι → ℝ} (hy : ∀ i, 0 ≤ y i)
    {V Q : MatrixC ι} (eq : diag y*V+V*diag y = Q)
    (hc : ∀ i j, y i=0 → y j=0 → V i j=0) :
    IntegrableOn (sandwich (heat (diag y)) Q) (Ioi 0) ∧
    (∫ s in Ioi (0:ℝ), sandwich (heat (diag y)) Q s) = V := by
  have hg i j := component_integral hy eq hc i j
  have he i (_ : i ∈ Finset.univ) :
      Integrable (fun s => ∑ j, component y Q i j s) (volume.restrict (Ioi 0)) :=
    integrable_finset_sum _ fun j _ => (hg i j).1
  have hs : sandwich (heat (diag y)) Q =
      fun s => ∑ i, ∑ j, component y Q i j s := funext fun s => component_expansion y Q s
  rw [hs]
  refine ⟨integrable_finset_sum _ he,?_⟩
  rw [integral_finset_sum _ he]
  conv_rhs => rw [matrix_eq_sum_single V]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ (f:=fun j => component y Q i j) (fun j _ => (hg i j).1)]
  exact Finset.sum_congr rfl fun j _ => (hg i j).2

theorem gapless_transfer {A L : ℝ → MatrixC ι} {V Q : MatrixC ι} {t M : ℝ}
    (ha : HasDerivAt A V t) (hl : HasDerivAt L Q t)
    (hs : ∀ᶠ z in 𝓝 t, A z * A z = L z + M^2 • (1 : MatrixC ι))
    (hc : ∀ᶠ z in 𝓝 t, SpectralLower (A z) 0)
    {y : ι → ℝ} (hy : ∀ i, 0 ≤ y i) (hd : A t=diag y) (r : ℝ) :
    let P := fun t v => heat (shift M (A t)) v
    A t*V+V*A t = Q ∧
    IntegrableOn (sandwich (heat (A t)) Q) (Ioi 0) ∧
    V= (∫ s in Ioi (0:ℝ), heat (A t) s * Q * heat (A t) s) ∧
    HasDerivAt (fun z => P z r)
      (-(∫ v in (0:ℝ)..r, P t (r-v) * V * P t v)) t ∧
    (∀ i j, y i=0 → y j=0 → V i j=0 ∧ Q i j=0 ∧
      HasDerivAt (fun z => P z r i j) 0 t) := by
  have he : A t*V+V*A t = Q := by
    rw [add_comm]
    exact (ha.mul ha).unique ((hl.add_const _).congr_of_eventuallyEq hs)
  refine ⟨he,?_⟩
  have hv := fun (i j : ι) (hi : y i=0) (hj : y j=0) => corner_zero ha hc hd hi hj
  rw [hd] at he
  obtain ⟨hi,eq⟩ := finite_gapless_sylvester hy he hv
  rw [←hd] at hi eq
  have hh := duhamel (show HasDerivAt (fun z => shift M (A z)) V t from ha.sub_const _) r
  refine ⟨hi,eq.symm,hh,fun i j h1 h2 => ⟨hv i j h1 h2,?_,?_⟩⟩
  · rw [←he,Matrix.add_apply,diag,diagonal_mul,mul_diagonal,hv i j h1 h2]
    simp
  · let J := (Matrix.entryLinearMap ℝ ℂ i j : MatrixC ι →ₗ[ℝ] ℂ).toContinuousLinearMap
    have h := J.hasFDerivAt.comp_hasDerivAt t hh
    change HasDerivAt (fun z => heat (shift M (A z)) r i j)
      ((-insertion (shift M (A t)) (shift M (A t)) V r) i j) t at h
    have hs' : shift M (A t)=diag (fun i => y i - M) := by
      rw [shift,hd,diag,← Matrix.diagonal_one,← diagonal_smul,diagonal_sub]
      simp [diag,Complex.real_smul]
    rw [hs',Matrix.neg_apply,entry_insertion] at h
    simp only [heat_diag] at h
    simp only [diag,diagonal_mul,mul_diagonal,hv i j h1 h2,zero_mul,mul_zero,
      intervalIntegral.integral_zero,neg_zero] at h
    exact h

end UV.VariationFinish
