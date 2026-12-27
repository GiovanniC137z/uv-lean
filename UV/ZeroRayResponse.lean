import UV.ZeroRayCubic
import UV.ContinueRelativeVarianceVacuum

/-! Common-depth response. For the two remaining Wick contractions
it suffices to estimate the single-loop density and the vacuum term
per unit volume. The four box two-mark vertices are fixed throughout. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology
namespace UV.RelativeSoft

open private softCovariance_bound from UV.ContinueRelativeVarianceLimit

variable {μ : Measure Depth} [IsProbabilityMeasure μ] {κ α m : ℝ}

omit [IsProbabilityMeasure μ] in
theorem inverse_L2 (hμ : ∀ N : ℕ, Integrable (fun r : Depth => ((r : ℝ)⁻¹) ^ N) μ)
    (N : ℕ) : MemLp (fun r : Depth => ((r : ℝ)⁻¹) ^ N) 2 μ := by
  apply (memLp_two_iff_integrable_sq (hμ N).aestronglyMeasurable).mpr
  simp_rw [← pow_mul]
  exact hμ (N * 2)

theorem single_loop_negligible {M : Depth → ℝ} (hM : MemLp M 2 μ)
    {u : ℝ → Fin 4 → Depth → ℝ}
    (hu : ∀ R : ℝ, 1 ≤ R → ∀ j r, |u R j r| ≤ M r) :
    Tendsto (fun R : ℝ => R⁻¹ ^ 2 * ∑ j, softRayWeight j * ∫ r, u R j r ∂μ) atTop (𝓝 0) := by
  let i := ∫ r, M r ∂μ
  have h := (tendsto_inv_atTop_zero : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0)).pow 2
  have h₀ : Tendsto (fun R : ℝ => R⁻¹ ^ 2 * (8 * i)) atTop (𝓝 0) := by
    simpa using h.mul_const (8 * i)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun R => norm_nonneg _) ?_ h₀
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  calc
    _ ≤ ∑ j, |softRayWeight j * ∫ r, u R j r ∂μ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |softRayWeight j| * i := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      simpa [Real.norm_eq_abs, i] using
        norm_integral_le_of_norm_le (f := u R j) (hM.integrable one_le_two)
          (Eventually.of_forall fun r => by simpa [Real.norm_eq_abs] using hu R hR j r)
    _ = _ := by rw [← Finset.sum_mul, softRay_absolute_weights]

theorem common_vacuum_negligible (hκ : 0 < κ) (hα : 0 < α) (hm : 0 < m)
    (hμ : ∀ N : ℕ, Integrable (fun r : Depth => ((r : ℝ)⁻¹) ^ N) μ)
    (z : ℝ) {v : ℝ → Depth → ℝ} {B : ℝ} (hB : 0 ≤ B) (M : ℕ)
    (hvm : ∀ R : ℝ, 1 ≤ R → AEStronglyMeasurable (v R) μ)
    (hv : ∀ R : ℝ, 1 ≤ R → ∀ r : Depth,
      |v R r| ≤ (2 * π * R) ^ 4 * (B * ((r : ℝ)⁻¹) ^ M)) :
    Tendsto (fun R : ℝ => R⁻¹ ^ 2 * ∑ j, softRayWeight j *
      covariance (v R) (sampledRay κ α m z R j) μ) atTop (𝓝 0) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (4 * α)
  obtain ⟨C,hC,H⟩ := cubic_difference hκ hα hm hN.le z
  obtain ⟨_,_,hk,_,_⟩ := sampledRay_L2 hκ hα hm hμ z
  let W := fun r : Depth => ((r : ℝ)⁻¹) ^ (M + (N + N))
  have hw : MemLp W 2 μ := inverse_L2 hμ _
  have hn (r : Depth) : 0 ≤ W r := pow_nonneg (inv_nonneg.mpr r.property.1.le) _
  let I := (∫ r, W r ^ 2 ∂μ) + (∫ r, W r ∂μ) ^ 2
  let a := (2 * π) ^ 4 * B * C * I
  have hz : Tendsto (fun R : ℝ => a * R⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0)).const_mul a
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hz
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  have hp := zero_lt_one.trans_le hR
  have h1 (r : Depth) : 1 ≤ (r : ℝ)⁻¹ := (one_le_inv₀ r.property.1).mpr r.property.2.le
  let V := (2 * π * R) ^ 4 * B
  have hV : 0 ≤ V := by unfold V; positivity
  have vb (r : Depth) : |v R r| ≤ V * W r := by
    apply (hv R hR r).trans
    unfold V W
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (h1 r) (by omega)) hV
  have vi : MemLp (v R) 2 μ := (hw.const_mul V).mono' (hvm R hR)
    (ae_of_all _ fun r => by simpa only [Real.norm_eq_abs] using vb r)
  let d := fun r => ∑ j, softRayWeight j * sampledRay κ α m z R j r
  have di : MemLp d 2 μ :=
    memLp_finset_sum _ fun j _ => (hk R hR j).const_mul (softRayWeight j)
  have db (r : Depth) : |d r| ≤ C / R ^ 3 * W r := by
    apply (H R hR r).trans
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (h1 r) (by omega)) (by positivity)
  have cid : (∑ j, softRayWeight j * covariance (v R) (sampledRay κ α m z R j) μ) =
      covariance (v R) d μ := by
    unfold d
    rw [covariance_fun_sum_right (Y := v R)
      (X := fun j r => softRayWeight j * sampledRay κ α m z R j r)
      (fun j => (hk R hR j).const_mul (softRayWeight j)) vi]
    simp_rw [covariance_mul_right]
  rw [cid,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (softCovariance_bound hw hn vi di hV vb db)
    (sq_nonneg R⁻¹)).trans_eq (by dsimp only [a,V,I]; field_simp)

omit [IsProbabilityMeasure μ] in
theorem divergence_from_limit {P : ℝ → Fin 4 → ℝ} {K : Depth → ℝ}
    (hlimit : Tendsto (fun R : ℝ => R⁻¹ ^ 2 * ∑ j, softRayWeight j * P R j) atTop
      (𝓝 ((25 : ℝ) / 48 * variance K μ))) (hvar : 0 < variance K μ) (R₀ C : ℝ) :
    ∃ R ≥ R₀, 1 ≤ R ∧ ∃ j, C < |P R j| := by
  let a := (25 : ℝ) / 48 * variance K μ
  have ha : 0 < a := mul_pos (by norm_num) hvar
  have hbig := hlimit.eventually_const_lt (show a / 2 < a by linarith)
  have hzero : Tendsto (fun R : ℝ => R⁻¹ ^ 2 * (8 * C)) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0)).pow 2
    simpa using h.mul_const (8 * C)
  have hsmall := hzero.eventually_lt_const (show 0 < a / 2 by linarith)
  have he : ∀ᶠ R : ℝ in atTop, R₀ ≤ R ∧ 1 ≤ R ∧
      a / 2 < R⁻¹ ^ 2 * (∑ j, softRayWeight j * P R j) ∧
      R⁻¹ ^ 2 * (8 * C) < a / 2 :=
    (eventually_ge_atTop R₀).and ((eventually_ge_atTop 1).and (hbig.and hsmall))
  obtain ⟨R, hR, hRone, hb, hs⟩ := he.exists
  refine ⟨R, hR, hRone, ?_⟩
  by_contra! hC
  have hsum : (∑ j, softRayWeight j * P R j) ≤ 8 * C := calc
    _ ≤ |∑ j, softRayWeight j * P R j| := le_abs_self _
    _ ≤ ∑ j, |softRayWeight j * P R j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |softRayWeight j| * C := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hC j) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, softRay_absolute_weights]
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left hsum (sq_nonneg R⁻¹))) (hs.trans hb)

theorem response_of_loops (hκ : 0 < κ) (hα : 0 < α) (hm : 0 < m)
    (hμ : ∀ N : ℕ, Integrable (fun r : Depth => ((r : ℝ)⁻¹) ^ N) μ)
    (htip : ChargesDepthTip μ) {z : ℝ} (hz : z ≠ 0)
    {u : ℝ → Fin 4 → Depth → ℝ} {v : ℝ → Depth → ℝ}
    {A B : ℝ} (hB : 0 ≤ B) (L M : ℕ)
    (hu : ∀ R : ℝ, 1 ≤ R → ∀ j r, |u R j r| ≤ A * ((r : ℝ)⁻¹) ^ L)
    (hvm : ∀ R : ℝ, 1 ≤ R → AEStronglyMeasurable (v R) μ)
    (hv : ∀ R : ℝ, 1 ≤ R → ∀ r : Depth,
      |v R r| ≤ (2 * π * R) ^ 4 * (B * ((r : ℝ)⁻¹) ^ M)) :
    let P := fun R j => softFourthCoefficient μ (u R j) (v R)
      (sampledRay κ α m z R j) (softRayIndex j / R)
    let K := commonDepthContinuumCoeff κ α m z
    Tendsto (fun R : ℝ => R⁻¹ ^ 2 * ∑ j, softRayWeight j * P R j) atTop
      (𝓝 ((25 : ℝ) / 48 * variance K μ)) ∧
    0 < (25 : ℝ) / 48 * variance K μ ∧
    ∀ R₀ C : ℝ, ∃ R ≥ R₀, 1 ≤ R ∧ ∃ j, C < |P R j| := by
  intro P K
  obtain ⟨hk,hp⟩ := variance_summand_limit hκ hα hm hμ htip hz
  have hl := ((single_loop_negligible ((inverse_L2 hμ L).const_mul A) hu).add
    (common_vacuum_negligible hκ hα hm hμ z hB M hvm hv)).add hk
  have ht : Tendsto (fun R : ℝ => R⁻¹ ^ 2 * ∑ j, softRayWeight j * P R j)
      atTop (𝓝 ((25 : ℝ) / 48 * variance K μ)) := by
    simpa only [P,K,softFourthCoefficient,mul_add,Finset.sum_add_distrib,add_zero,zero_add] using hl
  exact ⟨ht,hp,divergence_from_limit ht (pos_of_mul_pos_right hp (by norm_num))⟩

end UV.RelativeSoft
