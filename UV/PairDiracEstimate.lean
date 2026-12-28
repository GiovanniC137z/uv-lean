import UV.PairDiracTwoPoint
import UV.PairDiracBasepoint

/-! Fixed-time estimate in the rooted resolvent representation,
including the shell factor at every leg. The spectral line and
charged circulation are integrated absolutely before proper time. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (T : Momentum →ₗᵢ[ℝ] Y d) (L m : ℝ) (S : Finset ι)

def weightedMark (x : Data ι) (i : ι) :=
  shell T L (transfers x i)*(lengthAt x i:ℂ)

def heatScale (m t : ℝ) (n : ℕ) := Real.exp (-(m^2)*t)*t^(n-2)

def unweightedRow (x : Data ι) (t : ℝ) :=
  (∏ i∈S,shell T L (transfers x i)) •
    (Real.exp (-(m^2)*t)*(Real.sqrt t)^S.card/t^2) • (∫ k,chargeRow S x t k)

def scaledMarks (x : Data ι) (t : ℝ) :=
  (heatScale m t S.card:ℂ)*∏ i∈S,weightedMark T L x i

omit [Fintype ι] [DecidableEq ι] in
theorem scale_mark_norm (x : Data ι) {t : ℝ} (ht : 0<t) :
    ‖scaledMarks T L m S x t‖=
      heatScale m t S.card * ∏ i∈S,‖transfers x i‖*‖shell T L (transfers x i)‖ := by
  rw [scaledMarks,norm_mul,norm_prod,Complex.norm_real,Real.norm_of_nonneg
    (by unfold heatScale;positivity)]
  simp only [weightedMark,norm_mul,Complex.norm_real,transfer_length,Real.norm_eq_abs,mul_comm]

theorem rooted_estimate (hS : 2≤S.card) :
    ∃ A : Data ι × ℝ → ℝ × Momentum → Spin,Uniform circulation A ∧ ∃ C : ℝ,
      0≤C ∧ ∀ (x : Data ι) (t : ℝ),0<t →
      unweightedRow T L m S x t =
        (∫ p,scaledMarks T L m S x t • A (x,t) p ∂circulation) ∧
      (∫ p,‖scaledMarks T L m S x t • A (x,t) p‖ ∂circulation)≤
        C*(heatScale m t S.card * ∏ i∈S,‖transfers x i‖*‖shell T L (transfers x i)‖) := by
  obtain ⟨A,hA,h⟩ := closed_rows S
  obtain ⟨C,hc,hb⟩ := hA.2.1
  refine ⟨A,hA,C,hc,fun x t ht => ⟨?_,?_⟩⟩
  · have he : Real.exp (-(m^2)*t)*(Real.sqrt t)^S.card/t^2 *
        ((Real.sqrt t)^S.card*∏ i∈S,lengthAt x i)=
        heatScale m t S.card * ∏ i∈S,lengthAt x i := by
      rw [heatScale,pow_sub₀ _ ht.ne' hS,←mul_assoc,div_mul_eq_mul_div,
        mul_assoc _ ((Real.sqrt t)^S.card),←mul_pow,Real.mul_self_sqrt ht.le,mul_div_assoc,div_eq_mul_inv]
    rw [unweightedRow,(h x t).2,smul_smul,he,←real_spin,smul_smul,integral_smul,
      scaledMarks,Complex.ofReal_mul]
    simp only [weightedMark,Finset.prod_mul_distrib,Complex.ofReal_prod]
    congr 1
    ring
  simp only [norm_smul,integral_const_mul]
  rw [←scale_mark_norm T L m S x ht,mul_comm C]
  exact mul_le_mul_of_nonneg_left (hb _).2 (norm_nonneg _)

end UV.PairPlane.Diagonal
