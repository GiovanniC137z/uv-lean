import UV.ThermalFinishFourier
import UV.ContinueFourierHoppingTorusSum

/-! A bound for closed charged words that is uniform in the mark
positions, all frequency translations, and the number of unmarked hops.
The only trace cost depending on depth is paid by one spatial slot. -/
noncomputable section
open MeasureTheory Real Set
open scoped ENNReal
namespace UV.SectorPlane.Instantaneous

def scaled (t : HoppingSpatialSlot) (σ : ℝ) : HoppingSpatialSlot :=
  ⟨t.degree,t.direction,σ • t.shift,fun j => σ • t.marks j⟩

theorem scaled_value (t : HoppingSpatialSlot) (σ : ℝ) (k : Spatial) :
    t.value σ k = σ^t.degree * (scaled t σ).value 1 (σ • k) := by
  rcases t with ⟨n,u,b,q⟩
  simp only [HoppingSpatialSlot.value,scaled,twoBandGaussianWilsonMark,twoBandGaussianMarkAverage]
  rw [←integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro s
  dsimp only
  rw [ordered_torus_gaussian_derivative_scale 1 σ u]
  simp only [smul_add,Finset.smul_sum,smul_comm σ]

variable {κ : ℝ} (hκ : 0 < κ) {δ : Fin 3 → ℝ} (hδ : ∀ i, 0 < δ i)

private def tailCost (κ : ℝ) (M : ℕ) := max 1 (sqrt κ) * hoppingSpatialBudget zero_lt_one M

private theorem tail_one (κ : ℝ) (M : ℕ) : 1 ≤ tailCost κ M :=
  one_le_mul_of_one_le_of_one_le (le_max_left _ _) (hopping_spatial_budget_one _ _)

include hκ in
private theorem tail_bound (r : Depth) (M : ℕ) (T : List HoppingSpatialSlot)
    (hD : hoppingSpatialDegree T ≤ M) (k : Spatial) :
    ‖hoppingSpatialProduct (sqrt (κ*(r:ℝ))) T k‖ ≤ (tailCost κ M)^hoppingSpatialDegree T := by
  induction T with
  | nil => simp [hoppingSpatialProduct,hoppingSpatialDegree]
  | cons t T ih =>
    let σ := sqrt (κ*(r:ℝ))
    have hσ : σ ≤ max 1 (sqrt κ) :=
      (Real.sqrt_le_sqrt (mul_le_of_le_one_right hκ.le r.2.2)).trans (le_max_right _ _)
    change t.degree+hoppingSpatialDegree T ≤ M at hD
    have ht : ‖(scaled t σ).value 1 (σ • k)‖ ≤ hoppingSpatialBudget zero_lt_one M^t.degree := by
      have h : hoppingSpatialDegree [scaled t σ] ≤ M := by simp [hoppingSpatialDegree,scaled]; omega
      simpa [hoppingSpatialProduct,hoppingSpatialDegree,scaled] using
        hopping_spatial_product_sup zero_lt_one [scaled t σ] h (σ • k)
    change ‖t.value σ k * hoppingSpatialProduct σ T k‖ ≤ _^(t.degree+hoppingSpatialDegree T)
    rw [norm_mul,pow_add]
    apply mul_le_mul _ (ih (by omega)) (norm_nonneg _) (pow_nonneg (zero_le_one.trans (tail_one _ _)) _)
    rw [scaled_value,norm_mul,Real.norm_of_nonneg (pow_nonneg (sqrt_nonneg _) _),tailCost,mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (sqrt_nonneg _) hσ _) ht (norm_nonneg _)
      (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _)

private theorem depth_trace (r : Depth) : (sqrt (r:ℝ))⁻¹^3 ≤ (1+(r:ℝ)⁻¹)^2 := by
  have h : 1 ≤ (sqrt (r:ℝ))⁻¹ :=
    (one_le_inv₀ (sqrt_pos.mpr r.2.1)).mpr (sqrt_le_one.mpr r.2.2)
  apply (pow_le_pow_right₀ h (by decide : 3 ≤ 4)).trans
  rw [show (4:ℕ)=2*2 by decide,pow_mul,inv_pow,sq_sqrt r.2.1.le]
  exact pow_le_pow_left₀ (inv_nonneg.mpr r.2.1.le) (by linarith) _

include hδ hκ in
private theorem head_fixed (n : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ (r : Depth)
    (u : Fin n → UnitVector Spatial) (b : Spatial) (q : Fin n → Spatial),
    let F := fun k => twoBandGaussianWilsonMark 1 (sqrt (κ*(r:ℝ))) u b q (orderedTorusMomentum δ k)
    Integrable F Measure.count ∧ (∫ k, ‖F k‖ ∂Measure.count) ≤ D*(1+(r:ℝ)⁻¹)^2 := by
  obtain ⟨B,hB,h⟩ := ordered_torus_averaged_marks hδ hκ 1 n (twoBandPathFractions n)
  refine ⟨B*(sqrt κ)^n,by positivity,?_⟩
  intro r u b q F
  have hsum := h r r.2.1 r.2.2 u (fun s => b+∑ j, s j • q j) (by fun_prop)
  have hL : (∫⁻ k, ‖F k‖ₑ ∂Measure.count) ≤ ENNReal.ofReal (B*(sqrt (κ*(r:ℝ)))^n*(sqrt (r:ℝ))⁻¹^3) := by
    rw [lintegral_count]; exact hsum
  have hi : Integrable F Measure.count :=
    ⟨(measurable_of_countable F).aestronglyMeasurable,hL.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hi,?_⟩
  rw [←ofReal_integral_norm_eq_lintegral_enorm hi] at hL
  apply ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hL).trans
  have hσ := Real.sqrt_le_sqrt (mul_le_of_le_one_right hκ.le r.2.2)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sqrt_nonneg _) hσ _) hB)
    (depth_trace r) (by positivity) (by positivity)

include hκ hδ in
/-- Closed component with all orders on each marked temporal interval,
including translations supplied by the switches and tree routing. -/

theorem charged_cost {m : ℝ} (hm : 0 < m) (g : ℝ) (M : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (r : Depth) {N : ℕ} (L : HoppingFourierComponent true N), L.valid m M →
      let F := L.word δ g (sqrt (κ*(r:ℝ)))
      Integrable F (hoppingFourierMeasure true) ∧
      (∫ x, ‖F x‖ ∂hoppingFourierMeasure true) ≤
        (D*(1+(r:ℝ)⁻¹)^2*(|g|/m)^N)*∏ j, (L.time j).weight := by
  let B := ∑ i : Fin (M+1), (head_fixed hκ hδ i.val).choose
  let K := tailCost κ M
  let C := |g|^2*(Real.pi/m)*hoppingOrderConstant m M^(M+2)
  have hC : 0 ≤ C := by
    have h := zero_le_one.trans (hopping_order_constant_one m M)
    unfold C; positivity
  have hK : 1 ≤ K := tail_one κ M
  have hB : 0 ≤ B := Finset.sum_nonneg (fun i _ => (head_fixed hκ hδ i.val).choose_spec.1)
  refine ⟨C*(B*K^M),by positivity,?_⟩
  intro r N L hL F
  let U : HoppingFourierLoop N := ⟨L.time,L.space⟩
  let σ := sqrt (κ*(r:ℝ))
  let S := List.ofFn (fun j : Fin (N+1) => U.space j.succ)
  let t := U.space 0
  have hs : (∑ j, (U.space j).degree) ≤ M := hL.2.2
  rw [Fin.sum_univ_succ] at hs
  have hD : t.degree+hoppingSpatialDegree S ≤ M := by
    simpa only [t,S,hoppingSpatialDegree,List.map_ofFn,List.sum_ofFn,Function.comp_def] using hs
  let i : Fin (M+1) := ⟨t.degree,by omega⟩
  have h := (head_fixed hκ hδ i.val).choose_spec.2 r t.direction t.shift t.marks
  have hb : (head_fixed hκ hδ i.val).choose ≤ B :=
    Finset.single_le_sum (fun (j : Fin (M+1)) _ => (head_fixed hκ hδ j.val).choose_spec.1) (Finset.mem_univ i)
  let H := fun k => ∏ j, (U.space j).value σ (orderedTorusMomentum δ k)
  have he (k) : H k = (t.value σ (orderedTorusMomentum δ k))*hoppingSpatialProduct σ S (orderedTorusMomentum δ k) := by
    simp only [H,t,S,Fin.prod_univ_succ,hoppingSpatialProduct,List.map_ofFn,List.prod_ofFn,Function.comp_def]
  have hp (k) : ‖H k‖ ≤ ‖t.value σ (orderedTorusMomentum δ k)‖*K^M := by
    rw [he,norm_mul]
    exact mul_le_mul_of_nonneg_left ((tail_bound hκ r M S (by omega) _).trans
      (pow_le_pow_right₀ hK (by omega))) (norm_nonneg _)
  have hdom := h.1.norm.mul_const (K^M)
  have hi : Integrable H Measure.count := hdom.mono' (measurable_of_countable _).aestronglyMeasurable (ae_of_all _ hp)
  have hcost : (∫ k, ‖H k‖ ∂Measure.count) ≤ B*(1+(r:ℝ)⁻¹)^2*K^M := by
    apply (integral_mono hi.norm hdom hp).trans
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (h.2.trans (mul_le_mul_of_nonneg_right hb (sq_nonneg _)))
      (pow_nonneg (zero_le_one.trans hK) _)
  obtain ⟨h₁,h₂⟩ := U.cost_for hm g σ hL Measure.count (orderedTorusMomentum δ) _ ⟨hi,hcost⟩
  refine ⟨h₁,h₂.trans_eq ?_⟩
  change (C*_*_)*U.weight = _*U.weight
  ring

end UV.SectorPlane.Instantaneous
