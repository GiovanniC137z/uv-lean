import UV.PairPlaneWave
import UV.ContinueNormalPhotonEnvelope

noncomputable section
namespace UV.PairPlane
open MeasureTheory MeasureTheory.Measure Set Metric Real Filter
open scoped RealInnerProductSpace ENNReal Topology ComplexConjugate
variable {d : ℕ} {L t x : ℝ}

variable {ι : Type*} [Fintype ι]

def edge (T : OSFourSpace →ₗᵢ[ℝ] WilsonBallSpace ι) (L : ℝ) (q : OSFourSpace) :=
  ‖normalShellCharacteristic (L • T q)‖^2

theorem edge_cont (T : OSFourSpace →ₗᵢ[ℝ] WilsonBallSpace ι) (L : ℝ) : Continuous (edge T L) :=
  (normal_shell_characteristic_continuous.comp (continuous_const.smul T.continuous)).norm.pow _

theorem edge_bound (T : OSFourSpace →ₗᵢ[ℝ] WilsonBallSpace ι) (L : ℝ) (q : OSFourSpace) :
    0 ≤ edge T L q ∧ edge T L q ≤ 1 :=
  ⟨sq_nonneg _,pow_le_one₀ (norm_nonneg _) (normal_shell_characteristic_le_one _)⟩

theorem edge_int (T : OSFourSpace →ₗᵢ[ℝ] WilsonBallSpace ι) (hL : 0 < L) :
    Integrable (edge T L) := by
  have hd := T.toLinearMap.finrank_le_finrank_of_injective T.injective
  rw [finrank_euclideanSpace_fin,finrank_euclideanSpace] at hd
  obtain ⟨B,hB,h⟩ := normal_shell_pair_sharp ι (by omega)
  let K := Fintype.card ι+1
  let r := min 1 L
  have hr : 0 < r := lt_min one_pos hL
  have hi := normal_photon_weight_integrable (volume (α:=OSFourSpace))
    (r:=K) (by rw [finrank_euclideanSpace_fin]; unfold K; omega)
  apply (hi.const_mul (B/r^K)).mono' (edge_cont T L).aestronglyMeasurable
  filter_upwards with q
  rw [Real.norm_of_nonneg (edge_bound _ _ _).1,normalPhotonWeight,←div_eq_mul_inv,div_div]
  apply (h (L • T q)).trans
  rw [norm_smul,Real.norm_of_nonneg hL.le,T.norm_map,←mul_pow]
  apply div_le_div_of_nonneg_left hB.le (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  rw [mul_add,mul_one]
  exact add_le_add (min_le_left _ _) (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))

theorem edge_cancel (T : OSFourSpace →ₗᵢ[ℝ] WilsonBallSpace ι) (L : ℝ) (q : OSFourSpace) :
    (‖q‖ * ‖normalShellCharacteristic (L • T q)‖)^2/‖q‖^2 ≤ edge T L q := by
  by_cases h : q = 0
  · simpa only [h,norm_zero,zero_mul,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      zero_div] using (edge_bound T L 0).1
  rw [mul_pow,mul_div_cancel_left₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr h)),edge]

theorem chord_tree_int {κ τ : Type*} [Fintype κ] [Fintype τ]
    (T : OSFourSpace →ₗᵢ[ℝ] WilsonBallSpace ι) (hL : 0 < L)
    (route : (κ → OSFourSpace) → τ → OSFourSpace) (hr : ∀ i, Measurable (route · i)) :
    Integrable (fun q => (∏ i, edge T L (q i)) * ∏ l, edge T L (route q l))
      (Measure.pi fun _ : κ => volume) := by
  have hi : Integrable (fun q : κ → OSFourSpace => ∏ i, edge T L (q i))
      (Measure.pi fun _ : κ => volume) := Integrable.fintype_prod fun _ => edge_int T hL
  apply hi.mono' (hi.aestronglyMeasurable.mul (Finset.measurable_prod _ (fun i _ =>
    (edge_cont T L).measurable.comp (hr i))).aestronglyMeasurable)
  filter_upwards with q
  have hn (q) := (edge_bound T L q).1
  dsimp only [Pi.mul_apply,Function.comp_apply]
  rw [norm_mul,Real.norm_of_nonneg (Finset.prod_nonneg (fun i _ => hn _)),
    Real.norm_of_nonneg (Finset.prod_nonneg (fun i _ => hn _))]
  exact mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ => hn _)
    (Finset.prod_le_one (fun _ _ => hn _) fun _ _ => (edge_bound _ _ _).2)

end UV.PairPlane
