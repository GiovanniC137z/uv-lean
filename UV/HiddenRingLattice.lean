import UV.ContinueNormalLatticePackets
import Mathlib.Analysis.MeanInequalities

/-! Uniform real-order summation on the full reciprocal four-lattice.
The shifts are arbitrary and need not be independent. -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal

namespace UV.HiddenRing

def translated (b : NormalReciprocalBasis) (s : ℝ) (c : OSFourSpace)
    (k : NormalReciprocalLattice b) : ℝ := (1 + ‖(k:OSFourSpace) + c‖) ^ (-s)

/-- Comparison on a fundamental domain works for every real exponent above four. -/
theorem translated_uniform (b : NormalReciprocalBasis) {s : ℝ} (hs : 4 < s) :
    (∀ c, Summable (translated b s c)) ∧
      BddAbove (Set.range fun c => ∑' k, translated b s c k) := by
  haveI : Countable (NormalReciprocalLattice b) :=
    inferInstanceAs (Countable (Submodule.span ℤ (Set.range (fun i : Fin 4 => b i))))
  obtain ⟨R,hR⟩ := (ZSpan.fundamentalDomain_isBounded b).exists_norm_le
  let d := max R 0
  have hd : 0 ≤ d := le_max_right ..
  let C := (1+d)^s
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let A := normalCellFactor b C
  let w := fun k : OSFourSpace => (1+‖k‖)^(-s)
  have hw : Integrable w := integrable_one_add_norm (μ := volume)
    (show (Module.finrank ℝ OSFourSpace : ℝ) < s by
      rw [finrank_euclideanSpace_fin]; norm_num; exact hs)
  have h (c : OSFourSpace) : Summable (translated b s c) ∧
      (∑' k, translated b s c k) ≤ A.toReal * (∫ k, w k) := by
    let g := fun k => w (k+c)
    have hg : Measurable g := by dsimp [g,w]; fun_prop
    have hn (k) : 0 ≤ g k := by dsimp [g,w]; positivity
    have hi := (measurePreserving_add_right volume c).integrable_comp_of_integrable hw
    have hc (k : NormalReciprocalLattice b) (x) (hx : x ∈ ZSpan.fundamentalDomain b) :
        g k ≤ C * g ((k:OSFourSpace)+x) := by
      have hnorm : 1+‖(k:OSFourSpace)+x+c‖ ≤ (1+d)*(1+‖(k:OSFourSpace)+c‖) := by
        rw [add_right_comm (k:OSFourSpace) x c]
        nlinarith [norm_add_le ((k:OSFourSpace)+c) x, mul_nonneg hd (norm_nonneg ((k:OSFourSpace)+c)),
          (hR x hx).trans (show R ≤ d from le_max_left ..)]
      dsimp only [g,C,w]
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
        ← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_eq_div, div_le_iff₀ (by positivity),
        ← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) hnorm (by linarith)
    obtain ⟨hi',hbd⟩ := normal_integral_from_cell_bound (normalLatticeMeasure b) volume hg hn hi A
      (normal_cell_factor_finite b C) (normal_lattice_cell_lintegral b C _
      (ENNReal.measurable_ofReal.comp hg) (fun k x hx => by
        rw [← ENNReal.ofReal_mul hC]; exact ENNReal.ofReal_le_ofReal (hc k x hx)))
    have hc' : AEMeasurable (fun k : NormalReciprocalLattice b => (k:OSFourSpace)) count :=
      measurable_subtype_coe.aemeasurable
    have hcount := (integrable_map_measure hg.aestronglyMeasurable hc').mp hi'
    constructor
    · exact (integrable_count_iff.mp hcount).congr fun k => Real.norm_of_nonneg (hn k)
    · change (∫ k, g k ∂normalLatticeMeasure b) ≤ A.toReal * (∫ k, w (k+c)) at hbd
      rw [integral_add_right_eq_self, normalLatticeMeasure,
        integral_map hc' hg.aestronglyMeasurable] at hbd
      have eq := integral_countable' hcount
      simp only [Function.comp_apply, real_def, count_singleton, ENNReal.toReal_one, one_smul] at eq
      rw [eq] at hbd
      exact hbd
  exact ⟨fun c => (h c).1, _, by rintro _ ⟨c,rfl⟩; exact (h c).2⟩

/-- Weighted AM–GM gives the exact discrete Hölder constant. Zero-order arrows
contribute one. The bound is the actual finite supremum, with no loss per arrow. -/
theorem shifted_product (b : NormalReciprocalBasis) {ι : Type*} [Fintype ι]
    (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i) (hS : 4 < ∑ i, s i) (c : ι → OSFourSpace) :
    Summable (fun k => ∏ i, translated b (s i) (c i) k) ∧
    (∑' k, ∏ i, translated b (s i) (c i) k) ≤
      ⨆ d : OSFourSpace, ∑' k, translated b (∑ i, s i) d k := by
  let S := ∑ i, s i
  have hp : 0 < S := lt_trans (by norm_num) hS
  let w := fun i => s i / S
  have hw (i) : 0 ≤ w i := div_nonneg (hs i) hp.le
  have hw1 : ∑ i, w i = 1 := by unfold w; rw [← Finset.sum_div]; exact div_self hp.ne'
  let f := fun (i : ι) k => w i * translated b S (c i) k
  obtain ⟨summ,bound⟩ := translated_uniform b hS
  have hsum : ∀ i ∈ (Finset.univ : Finset ι), Summable (f i) :=
    fun i _ => (summ (c i)).mul_left (w i)
  have hle (k : NormalReciprocalLattice b) : (∏ i, translated b (s i) (c i) k) ≤ ∑ i, f i k := by
    refine le_trans ?_ (Real.geom_mean_le_arith_mean_weighted Finset.univ w
      (fun i => translated b S (c i) k) (fun i _ => hw i) hw1 (fun i _ => by
        dsimp [translated]; positivity))
    apply le_of_eq
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp only [translated,w]
    rw [← Real.rpow_mul (by positivity), show -S * (s i / S) = -(s i) by field_simp]
  have major := summable_sum hsum
  have has := Summable.of_nonneg_of_le (fun k => Finset.prod_nonneg fun i _ => by
    dsimp [translated]; positivity) hle major
  refine ⟨has,(has.tsum_le_tsum hle major).trans ?_⟩
  rw [Summable.tsum_finsetSum hsum]
  let M := ⨆ d : OSFourSpace, ∑' k, translated b S d k
  calc
    _ ≤ ∑ i, w i * M := Finset.sum_le_sum fun i _ => by
      unfold f
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (le_ciSup bound (c i)) (hw i)
    _ = M := by rw [← Finset.sum_mul, hw1, one_mul]

end UV.HiddenRing
