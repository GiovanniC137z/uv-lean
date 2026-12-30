import UV.RevisionBoundarySchur
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable

/-! The reciprocal test with the vacuum integrated before the formal logarithm.
The extended nonnegative cost is meaningful even if a single coordinate
has infinite mean and a finite real Taylor coefficient cannot be taken. -/
noncomputable section
open MeasureTheory Polynomial
open scoped ENNReal
namespace UV.RevisionBoundary

variable {Ω ι κ : Type*} [MeasurableSpace Ω]

/-- Jet of the integrated partition through degree two. -/
def reciprocalJet (ν : Measure Ω) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (B : Ω → Matrix ι κ ℂ) : ℂ[X] :=
  C (∫ ω, (reciprocalDeterminant (B ω)).coeff 0 ∂ν) +
    C (∫ ω, (reciprocalDeterminant (B ω)).coeff 1 ∂ν) * X +
    C (∫ ω, (reciprocalDeterminant (B ω)).coeff 2 ∂ν) * X^2

/-- The normalized integral has zero linear coefficient. Every log truncation
has the form u + u² R(u) in u = Z−1. Even an arbitrary polynomial multiplying
u² has no effect on the quadratic coefficient. -/
theorem reciprocal_mean_log [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (B : Ω → Matrix ι κ ℂ)
    (hi : Integrable (fun ω => ∑ j, ∑ i, ‖B ω i j‖ ^ 2) ν) (R : ℂ[X]) :
    let u := reciprocalJet ν B - 1
    u.coeff 0 = 0 ∧ u.coeff 1 = 0 ∧
      (u + u^2 * R).coeff 2 = -((∫ ω, ∑ j, ∑ i, ‖B ω i j‖ ^ 2 ∂ν : ℝ) : ℂ) ∧
      ENNReal.ofReal ‖(u + u^2 * R).coeff 2‖ =
        ∫⁻ ω, ENNReal.ofReal (∑ j, ∑ i, ‖B ω i j‖ ^ 2) ∂ν := by
  let a := fun ω => ∑ j, ∑ i, ‖B ω i j‖ ^ 2
  have ha (ω) : 0 ≤ a ω := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  let z : ℂ := -((∫ ω, a ω ∂ν : ℝ) : ℂ)
  have hz : reciprocalJet ν B - 1 = C z * X^2 := by
    simp only [reciprocalJet, fun ω => (reciprocal_determinant_coefficients (B ω)).1,
      fun ω => (reciprocal_determinant_coefficients (B ω)).2.1,
      reciprocal_determinant_quadratic_hilbert_schmidt, integral_neg]
    change C (∫ _ : Ω, (1 : ℂ) ∂ν) + C (∫ _ : Ω, (0 : ℂ) ∂ν) * X +
      C (-(∫ ω, (↑(a ω) : ℂ) ∂ν)) * X ^ 2 - 1 = _
    rw [show (∫ ω, (↑(a ω) : ℂ) ∂ν) = ((∫ ω, a ω ∂ν : ℝ) : ℂ) from
      integral_ofReal (𝕜 := ℂ) (f := a) (μ := ν)]
    simp [z]
  dsimp only
  rw [hz]
  have h : ((C z * X^2)^2 * R).coeff 2 = 0 := by
    apply ((X_pow_dvd_iff (n := 4)).mp ?_ 2 (by decide))
    exact ⟨C z ^ 2 * R,by ring⟩
  simp only [coeff_add,h,add_zero,coeff_mul_X_pow']
  have hn := integral_nonneg (μ := ν) (f := a) ha
  simpa [z,Complex.norm_real,Real.norm_of_nonneg hn,a] using
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all ν ha)

def reciprocalWeight (B : Ω → Matrix ι κ ℂ) (x : κ × ι) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (‖B ω x.2 x.1‖ ^ 2)

open scoped Classical in
def reciprocalCost (ν : Measure Ω) (B : Ω → Matrix ι κ ℂ) (s : Finset κ × Finset ι) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal ‖(reciprocalDeterminant
    (Matrix.of fun (i : s.2) (j : s.1) => B ω i j)).coeff 2‖ ∂ν

theorem reciprocal_cost_entries (ν : Measure Ω) (B : Ω → Matrix ι κ ℂ)
    (hm : ∀ i j, Measurable (fun ω => B ω i j)) (s : Finset κ × Finset ι) :
    reciprocalCost ν B s =
      ∑ x ∈ s.1 ×ˢ s.2, ∫⁻ ω, reciprocalWeight B x ω ∂ν := by
  classical
  have hm' (x) : Measurable (reciprocalWeight B x) :=
    (hm x.2 x.1).norm.pow_const 2 |>.ennreal_ofReal
  rw [← lintegral_finset_sum _ (fun x _ => hm' x), reciprocalCost]
  apply lintegral_congr
  intro ω
  rw [reciprocal_determinant_quadratic_hilbert_schmidt,norm_neg,Complex.norm_real,
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Finset.sum_product]
  simp only [Matrix.of_apply, ENNReal.ofReal_sum_of_nonneg
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), reciprocalWeight]
  rw [Finset.sum_coe_sort s.1 (fun j => ∑ i : s.2, ENNReal.ofReal (‖B ω i j‖ ^ 2))]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_coe_sort s.2 (fun i => ENNReal.ofReal (‖B ω i j‖ ^ 2))

/-- Tonelli and rectangular cofinality. There is no assumption of integrability,
product structure, uniform domination, or independence of the common variables. -/
theorem reciprocal_tonelli [Countable ι] [Countable κ] (ν : Measure Ω) (B : Ω → Matrix ι κ ℂ)
    (hm : ∀ i j, Measurable (fun ω => B ω i j)) :
    Monotone (reciprocalCost ν B) ∧
    (⨆ s, reciprocalCost ν B s) = ∫⁻ ω, ∑' x, reciprocalWeight B x ω ∂ν := by
  classical
  constructor
  · intro s t h
    rw [reciprocal_cost_entries ν B hm,reciprocal_cost_entries ν B hm]
    exact Finset.sum_le_sum_of_subset (Finset.product_subset_product h.1 h.2)
  · have hm' (x) : Measurable (reciprocalWeight B x) :=
      (hm x.2 x.1).norm.pow_const 2 |>.ennreal_ofReal
    rw [lintegral_tsum (fun x => (hm' x).aemeasurable),
      ENNReal.tsum_eq_iSup_sum' (fun s : Finset κ × Finset ι => s.1 ×ˢ s.2)]
    · exact iSup_congr (reciprocal_cost_entries ν B hm)
    · intro t
      exact ⟨(t.image Prod.fst,t.image Prod.snd),fun x hx => Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem Prod.fst hx,Finset.mem_image_of_mem Prod.snd hx⟩⟩

/-- Finiteness of the integrated squared matrix-element sum is equivalent
to a single finite bound on the absolute quadratic coefficients. -/
theorem reciprocal_vacuum_criterion [Countable ι] [Countable κ] (ν : Measure Ω)
    (B : Ω → Matrix ι κ ℂ) (hm : ∀ i j, Measurable (fun ω => B ω i j)) :
    (∫⁻ ω, ∑' x, reciprocalWeight B x ω ∂ν) < ⊤ ↔
      ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ s, reciprocalCost ν B s ≤ C := by
  rw [← (reciprocal_tonelli ν B hm).2]
  exact ⟨fun h => ⟨_,h,le_iSup _⟩,fun ⟨_,h,hb⟩ => lt_of_le_of_lt (iSup_le hb) h⟩

open Filter
open scoped Topology Classical

/-- Whenever the cost is finite, the actual logarithmic quadratic
coefficients of the integrated finite sections tend to its negative. -/
theorem reciprocal_log_limit [Countable ι] [Countable κ] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (B : Ω → Matrix ι κ ℂ) (hm : ∀ i j, Measurable (fun ω => B ω i j))
    (hf : (∫⁻ ω, ∑' x, reciprocalWeight B x ω ∂ν) < ⊤)
    (R : Finset κ × Finset ι → ℂ[X]) :
    Tendsto (fun s : Finset κ × Finset ι =>
      let u := reciprocalJet ν (fun ω => Matrix.of fun (i : s.2) (j : s.1) => B ω i j) - 1
      (u + u^2 * R s).coeff 2) atTop
      (𝓝 (-(↑(∫⁻ ω, ∑' x, reciprocalWeight B x ω ∂ν).toReal : ℂ))) := by
  obtain ⟨hmo,hval⟩ := reciprocal_tonelli ν B hm
  have ht := tendsto_atTop_iSup hmo
  rw [hval] at ht
  refine ((Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((ENNReal.tendsto_toReal hf.ne).comp ht)).neg).congr' (Eventually.of_forall fun s => ?_)
  let D := fun ω => Matrix.of fun (i : s.2) (j : s.1) => B ω i j
  let a := fun ω => ∑ j, ∑ i, ‖D ω i j‖ ^ 2
  have hn : 0 ≤ a := fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he : reciprocalCost ν B s = ∫⁻ ω, ENNReal.ofReal (a ω) ∂ν := by
    unfold reciprocalCost
    apply lintegral_congr
    intro ω
    rw [reciprocal_determinant_quadratic_hilbert_schmidt,norm_neg,Complex.norm_real,
      Real.norm_of_nonneg (hn ω)]
  have hi : Integrable a ν := by
    refine ⟨Measurable.aestronglyMeasurable ?_,(hasFiniteIntegral_iff_ofReal (ae_of_all _ hn)).mpr ?_⟩
    · exact Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun i _ =>
        (hm i j).norm.pow_const _
    · rw [← he]
      exact lt_of_le_of_lt ((le_iSup (reciprocalCost ν B) s).trans_eq hval) hf
  change -(↑(reciprocalCost ν B s).toReal : ℂ) = _
  refine Eq.trans ?_ (reciprocal_mean_log ν D hi (R s)).2.2.1.symm
  rw [he,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all ν hn),
    ENNReal.toReal_ofReal (integral_nonneg (f := a) hn)]

end UV.RevisionBoundary
