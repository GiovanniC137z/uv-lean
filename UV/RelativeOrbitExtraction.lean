import UV.RelativeOrbitConclusion
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Identify the coefficient *before* passing to the density.
At order r the polynomial series of the logged determinant is locally
finite coefficientwise, even for arbitrarily large contact blocks. -/
noncomputable section
open MeasureTheory Filter Finset
open scoped Topology
namespace UV.SectorPlane.RelativeOrbit
variable {ι : Type} [Fintype ι] (q : ι → P) (d : ι → ℕ) (a : ι → ℂ)
  (u : ∀ i, Fin (d i) → UnitVector Spatial) (b : ι → Spatial) (p : ∀ i, Fin (d i) → Spatial)
  (g : ℝ) (S : Finset P)

def block (m σ : ℝ) (x : P) (n : ℕ) : Polynomial ℂ :=
  ∑ v : Fin (n+1) → ι, let l := List.ofFn v
    Polynomial.monomial (grade d l) (-((-1:ℂ)^(n+1)*weight a l) / ((n:ℂ)+1) *
      raw q (liftV (contact d u b p g σ)) (onsite d) S m g σ l x)

theorem log_blocks {m : ℝ} (hm : 0<m) (σ : ℝ) (x : P) :
    ∀ᶠ z : ℂ in 𝓝 0,
      let f := fun n => Polynomial.eval z (block q d a u b p g S m σ x n)
      Summable (fun n => ‖f n‖) ∧ quotient q (vary d a (liftV (contact d u b p g σ)) z)
        (vary d a (onsite d) z) S m g σ x z = Complex.exp (∑' n,f n) := by
  let F := liftV (contact d u b p g σ)
  filter_upwards [graded_log q d a F (onsite d) S hm g σ x] with z hz
  let c := fun n : ℕ => (∑ v : Fin (n+1) → ι, let l := List.ofFn v
    (-1:ℂ)^(n+1)*weight a l * raw q F (onsite d) S m g σ l x * z^grade d l) / (n+1)
  have he (n) : Polynomial.eval z (block q d a u b p g S m σ x n) = -c n := by
    simp only [block,c,Polynomial.eval_finset_sum,Polynomial.eval_monomial,Finset.sum_div,←sum_neg_distrib]
    apply sum_congr rfl
    intro v _
    unfold F
    ring
  simpa only [he,norm_neg,tsum_neg,c,F] using hz

theorem electric_coefficient (m σ : ℝ) (x : P) (r : ℕ) :
    HasSum (fun n => (block q d a u b p g S m σ x n).coeff r)
      (∑ v : Terms ι r, sectionTerm q d a u b p g m σ v S x) := by
  have hz (n : ℕ) (hn : n ∉ range r) : (block q d a u b p g S m σ x n).coeff r = 0 := by
    simp only [block,Polynomial.finset_sum_coeff,Polynomial.coeff_monomial]
    apply sum_eq_zero
    intro v _
    have h := degree_cutoff d (List.ofFn v)
    rw [List.length_ofFn] at h
    rw [mem_range] at hn
    split <;> first | rfl | omega
  have hh : HasSum (fun n => (block q d a u b p g S m σ x n).coeff r)
      (∑ n ∈ range r, (block q d a u b p g S m σ x n).coeff r) :=
    hasSum_sum_of_ne_finset_zero hz
  convert hh using 1
  rw [Fintype.sum_sigma,←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro n _
  simp only [block,Polynomial.finset_sum_coeff,Polynomial.coeff_monomial,sectionTerm,
    cyclic,labels,ite_mul,zero_mul]
end UV.SectorPlane.RelativeOrbit
