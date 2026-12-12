import UV.PairPlaneDisk

noncomputable section
namespace UV.PairPlane
open MeasureTheory MeasureTheory.Measure Set Metric Real Filter
open scoped RealInnerProductSpace ENNReal Topology ComplexConjugate
variable {d : ℕ} {L t x : ℝ}

def reference (M τ : ℝ) := 1/(τ*√(τ-M))
def kernel (u τ : ℝ) := τ^((-3:ℝ)/2) / √(1-u/τ)

theorem reference_mass {M : ℝ} (hM : 0 < M) :
    (∫ τ in Ioi M, reference M τ) = π/√M := by
  have he : (fun x => (Ioi M).indicator (reference M) (M+x)) =
      (Ioi (0:ℝ)).indicator (fun x => 1/((M+x)*√x)) := by
    funext x
    simp [indicator,reference]
  rw [←integral_indicator measurableSet_Ioi,← integral_add_left_eq_self _ M,he,
    integral_indicator measurableSet_Ioi]
  let g (x : ℝ) := 1/((M+x)*√x)
  have hr := integral_comp_rpow_Ioi g (p:=2) (by norm_num)
  norm_num [smul_eq_mul] at hr
  rw [← hr,← mul_inv_cancel_left₀ (sqrt_pos.mpr hM).ne'
    (∫ x in Ioi (0:ℝ), 2*x*g (x^2))]
  have hi := integral_comp_mul_left_Ioi (fun x => 2*x*g (x^2)) 0 (sqrt_pos.mpr hM)
  rw [mul_zero,smul_eq_mul] at hi
  rw [← hi,← integral_const_mul]
  have hs : π/√M = (2/√M)*(∫ x in Ioi (0:ℝ), (1+x^2)⁻¹) := by
    rw [integral_Ioi_inv_one_add_sq, arctan_zero]
    ring
  rw [hs,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hp : 0 < x := hx
  unfold g
  rw [Real.sqrt_sq (by positivity),mul_pow,sq_sqrt hM.le]
  field_simp
  ring_nf
  exact sq_sqrt hM.le

theorem kernel_le {u M τ : ℝ} (hu : u ≤ M) (hM : 0 < M) (hτ : M < τ) :
    ‖kernel u τ‖ ≤ reference M τ := by
  have hp := hM.trans hτ
  have hd : 0 < τ-u := by linarith
  have hpow : τ^((-3:ℝ)/2) = (τ*√τ)⁻¹ := by
    rw [show (-3:ℝ)/2 = -(1+1/2) by norm_num,Real.rpow_neg hp.le,Real.rpow_add hp,
      Real.rpow_one,sqrt_eq_rpow]
  rw [kernel,Real.norm_of_nonneg (by positivity),hpow,
    show 1-u/τ = (τ-u)/τ by field_simp,Real.sqrt_div hd.le,reference]
  have he : (τ*√τ)⁻¹/(√(τ-u)/√τ) = 1/(τ*√(τ-u)) := by field_simp
  rw [he]
  exact div_le_div_of_nonneg_left zero_le_one (by have := sub_pos.mpr hτ; positivity)
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hp.le)

theorem tail_bound {A : ℝ} (hA : 0 < A) (u : ℝ) :
    IntegrableOn (kernel u) (Ioi (max A u)) ∧
    (∫ τ in Ioi (max A u), kernel u τ) ≤ π/√A := by
  let M := max A u
  have hM : 0 < M := hA.trans_le (le_max_left _ _)
  have hi : IntegrableOn (reference M) (Ioi M) := by
    by_contra h
    exact (by positivity : π/√M ≠ 0) ((reference_mass hM).symm.trans (integral_undef h))
  have hb : ∀ᵐ τ ∂volume.restrict (Ioi M), ‖kernel u τ‖ ≤ reference M τ :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ h => kernel_le (le_max_right _ _) hM h
  have hk := hi.integrable.mono' (by apply Measurable.aestronglyMeasurable; unfold kernel; fun_prop) hb
  refine ⟨hk,(integral_mono_ae hk hi (hb.mono fun _ h => (le_abs_self _).trans h)).trans ?_⟩
  rw [reference_mass hM]
  exact div_le_div_of_nonneg_left pi_pos.le (sqrt_pos.mpr hA) (sqrt_le_sqrt (le_max_left _ _))

end UV.PairPlane
