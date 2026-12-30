import UV.GaplessCompression

/-! Each exponential in the Sylvester integral decays, except on the common zero block. The integrand vanishes identically there. -/

noncomputable section
open Real Set Filter MeasureTheory
open Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder ComplexConjugate
namespace UV.VariationFinish
variable {ι : Type*} [Fintype ι] [DecidableEq ι]



def component (y : ι → ℝ) (Q : MatrixC ι) (i j : ι) (s : ℝ) : MatrixC ι :=
  exp (-(y i+y j)*s) • Matrix.single i j (Q i j)

theorem component_expansion (y : ι → ℝ) (Q : MatrixC ι) (s : ℝ) :
    sandwich (heat (diag y)) Q s = ∑ i, ∑ j, component y Q i j s := by
  rw [matrix_eq_sum_single (sandwich _ _ _)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [sandwich,heat_diag]
  simp only [diag,mul_diagonal,diagonal_mul,component,Matrix.smul_single,
    Complex.real_smul]
  congr 1
  rw [show -(y i+y j)*s = -s*y i + -s*y j by ring,Real.exp_add,Complex.ofReal_mul]
  ring

theorem component_integral {y : ι → ℝ} (hy : ∀ i, 0 ≤ y i)
    {V Q : MatrixC ι} (eq : diag y*V+V*diag y = Q)
    (hc : ∀ i j, y i=0 → y j=0 → V i j=0)
    (i j : ι) :
    IntegrableOn (component y Q i j) (Ioi 0) ∧
    (∫ s in Ioi (0 : ℝ), component y Q i j s) = Matrix.single i j (V i j) := by
  have he : Q i j = (y i+y j) • V i j := by
    rw [←eq,Matrix.add_apply,diag,diagonal_mul,mul_diagonal,Complex.real_smul,Complex.ofReal_add]
    ring
  by_cases h : 0 < y i + y j
  · have hn : -(y i+y j)<0 := neg_neg_of_pos h
    constructor
    · exact (integrableOn_exp_mul_Ioi hn 0).smul_const _
    · unfold component
      rw [integral_smul_const,integral_exp_mul_Ioi hn,mul_zero,exp_zero,he,←Matrix.smul_single,
        smul_smul,show (-1 / -(y i+y j)) * (y i+y j)=1 by field_simp,one_smul]
  have hz := hc i j (by linarith [hy i,hy j]) (by linarith [hy i,hy j])
  simp [component,he,hz]
  unfold component
  simp [he,hz]

end UV.VariationFinish
