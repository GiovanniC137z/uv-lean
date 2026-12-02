import UV.WeightedRoutingSpectralBound

/-! The literal selected-width parameter envelope, uniform throughout
the positive parameter orthant. -/
noncomputable section
open Real Matrix
open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace UV

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def routingParameterConstant (C : Matrix I J ℝ) (s : RoutingRowSet I J) (r : ℝ) : ℝ :=
  |(routingBasisMatrix C s).det| ^ (-4 : ℝ) *
    (1 + ((routingSmallestSingularValue (routingBasisMatrix C s))⁻¹ ^ 2) ^ r)

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem routingMinimumWidth_inverse_power_sum [Nonempty J]
    (w : I → ℝ) (s : RoutingRowSet I J) {r : ℝ} (hw : ∀ i, 0 ≤ w i) :
    (routingMinimumWidth w s) ^ (-r) ≤ ∑ i ∈ s.1, (w i) ^ (-r) := by
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_inf' (routingRowSet_nonempty s) w
  change (s.1.inf' (routingRowSet_nonempty s) w) ^ (-r) ≤ _
  rw [he]
  exact Finset.single_le_sum (fun j _ => Real.rpow_nonneg (hw j) _) hi

/-- The determinant denominator is controlled by the exact selected
product, including its fourth power of the minor determinant. -/
theorem weightedRoutingGram_inverse_det_square_le
    (C : Matrix I J ℝ) (w : I → ℝ) (hw : ∀ i, 0 < w i)
    (s : RoutingRowSet I J) (hs : (routingBasisMatrix C s).det ≠ 0) :
    1 / (weightedRoutingGram C w).det ^ 2 ≤
      |(routingBasisMatrix C s).det| ^ (-4 : ℝ) * ∏ i ∈ s.1, (w i) ^ (-2 : ℝ) := by
  let d := |(routingBasisMatrix C s).det|
  let p := ∏ i ∈ s.1, w i
  have hd : 0 < d := abs_pos.mpr hs
  have hp : 0 < p := Finset.prod_pos fun i _ => hw i
  have hlow := weightedRoutingGram_selected_determinant_lower C w (fun i => (hw i).le) s
  have hbase : 0 < d ^ 2 * p := mul_pos (sq_pos_of_pos hd) hp
  have hsquare : (d ^ 2 * p) ^ 2 ≤ (weightedRoutingGram C w).det ^ 2 :=
    (sq_le_sq₀ hbase.le (hbase.le.trans hlow)).mpr hlow
  have h := one_div_le_one_div_of_le (sq_pos_of_pos hbase) hsquare
  apply h.trans_eq
  rw [Real.finset_prod_rpow _ _ (fun i _ => (hw i).le)]
  change 1 / (d ^ 2 * p) ^ 2 = d ^ (-4 : ℝ) * p ^ (-2 : ℝ)
  rw [Real.rpow_neg hd.le, Real.rpow_neg hp.le]
  norm_num
  ring

/-- The literal one-plus-sum width envelope follows from the actual
smallest singular value and actual Gram matrix. -/
theorem weightedRoutingGram_parameter_majorant [Nonempty J]
    (C : Matrix I J ℝ) (w : I → ℝ) (hw : ∀ i, 0 < w i)
    (hC : Function.Injective C.mulVec)
    (s : RoutingRowSet I J) (hs : (routingBasisMatrix C s).det ≠ 0)
    {r : ℝ} (hr : 0 ≤ r) :
    (1 + ‖(weightedRoutingGram C w)⁻¹‖ ^ r) / (weightedRoutingGram C w).det ^ 2 ≤
      routingParameterConstant C s r * (∏ i ∈ s.1, (w i) ^ (-2 : ℝ)) *
        (1 + ∑ i ∈ s.1, (w i) ^ (-r)) := by
  let b := (routingSmallestSingularValue (routingBasisMatrix C s))⁻¹ ^ 2
  let t := routingMinimumWidth w s
  have ht : 0 < t := (Finset.lt_inf'_iff (routingRowSet_nonempty s)).mpr fun i _ => hw i
  have hb : 0 ≤ b := sq_nonneg _
  have hinv := weightedRoutingGram_chord_inverse_bound C w hw hC s hs
  have hpow := Real.rpow_le_rpow (norm_nonneg _) hinv hr
  have he : (b / t) ^ r = b ^ r * t ^ (-r) := by
    rw [Real.div_rpow hb ht.le, Real.rpow_neg ht.le]
    rfl
  change ‖(weightedRoutingGram C w)⁻¹‖ ^ r ≤ (b / t) ^ r at hpow
  rw [he] at hpow
  have hmin := routingMinimumWidth_inverse_power_sum w s (r := r) (fun i => (hw i).le)
  have hsum : 0 ≤ ∑ i ∈ s.1, (w i) ^ (-r) :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hw i).le _
  have hbpow : 0 ≤ b ^ r := Real.rpow_nonneg hb r
  have hn : 1 + ‖(weightedRoutingGram C w)⁻¹‖ ^ r ≤
      (1 + b ^ r) * (1 + ∑ i ∈ s.1, (w i) ^ (-r)) := by
    have hprod := mul_le_mul_of_nonneg_left hmin hbpow
    change b ^ r * t ^ (-r) ≤ _ at hprod
    nlinarith
  have hd := weightedRoutingGram_inverse_det_square_le C w hw s hs
  calc
    _ = (1 + ‖(weightedRoutingGram C w)⁻¹‖ ^ r) *
        (1 / (weightedRoutingGram C w).det ^ 2) := by ring
    _ ≤ ((1 + b ^ r) * (1 + ∑ i ∈ s.1, (w i) ^ (-r))) *
        (|(routingBasisMatrix C s).det| ^ (-4 : ℝ) * ∏ i ∈ s.1, (w i) ^ (-2 : ℝ)) := by
      exact mul_le_mul hn hd (by positivity) (by positivity)
    _ = _ := by unfold routingParameterConstant; dsimp only [b]; ring

/-- Multiplication by all nonnegative Schwinger envelopes preserves the
selected-width bound without dropping any nonchord factor. -/
theorem weightedRoutingGram_full_parameter_majorant [Nonempty J]
    (C : Matrix I J ℝ) (w E : I → ℝ) (hw : ∀ i, 0 < w i)
    (hE : ∀ i, 0 ≤ E i) (hC : Function.Injective C.mulVec)
    (s : RoutingRowSet I J) (hs : (routingBasisMatrix C s).det ≠ 0)
    {r : ℝ} (hr : 0 ≤ r) :
    (∏ i, E i) * ((1 + ‖(weightedRoutingGram C w)⁻¹‖ ^ r) /
      (weightedRoutingGram C w).det ^ 2) ≤
      routingParameterConstant C s r * (∏ i, E i) *
        (∏ i ∈ s.1, (w i) ^ (-2 : ℝ)) * (1 + ∑ i ∈ s.1, (w i) ^ (-r)) := by
  have hE0 : 0 ≤ ∏ i, E i := Finset.prod_nonneg fun i _ => hE i
  have h := mul_le_mul_of_nonneg_left
    (weightedRoutingGram_parameter_majorant C w hw hC s hs hr)
    hE0
  convert h using 1
  ring

end UV
