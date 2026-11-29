import UV.ChargedRadialBasis

/-! Uniform summability of the inverse-radius costs in a positive-time
heat ensemble, including both signs of every nonzero angular mode. -/

noncomputable section
open MeasureTheory Set Real Filter UV.CollarEigenmode UV.ResumeCollarSpectral
open scoped Topology ENNReal
namespace UV.ChargedBridge

/-- The sublinear determinant estimate, after any positive heat interval,
also pays for two extra powers of energy. -/
theorem heat_envelope_quantitative {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t β : ℝ, 0 < t → t ≤ 1 → 2*t ≤ β →
      ∀ E : ℝ, 1 ≤ E →
      exp (-β*E)*(B*(1+E)*exp (B*(1+E)^(1/4:ℝ)*(1+log (2+E))^3)) ≤
        (12*B*exp (C*collarScale t+2*t)/t^3)*E⁻¹^2 := by
  obtain ⟨C,hC₀,hC⟩ := collar_exponent_upper hB.le
  refine ⟨C,hC₀,?_⟩
  intro t β ht ht₁ hβ' E hE
  let L := C*collarScale t+2*t
  let K := 12*B*exp L/t^3
  have hpE := zero_lt_one.trans_le hE
  let z := B*(1+E)^(1/4:ℝ)*(1+log (2+E))^3
  have hz : z-t*E ≤ L := by
    have h := hC t (2+E) ht ht₁ (by linarith)
    have hp : 0 ≤ (1+log (2+E))^3 := pow_nonneg (by linarith [log_nonneg (show 1 ≤ 2+E by linarith)]) _
    have hpow := Real.rpow_le_rpow (show 0 ≤ 1+E by linarith)
      (show 1+E ≤ 2+E by linarith) (show (0:ℝ) ≤ 1/4 by norm_num)
    have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hB.le) hp
    dsimp [L,z]
    linarith only [h,he]
  have he : exp (-β*E+z) ≤ exp (L-t*E) := exp_le_exp.mpr (by nlinarith only [hz,mul_le_mul_of_nonneg_right hβ' hpE.le])
  have hpow := Real.pow_div_factorial_le_exp (t*E) (mul_pos ht hpE).le 3
  norm_num [Nat.factorial] at hpow
  have hfac : (1+E)*E^2 ≤ 2*E^3 := by nlinarith only [mul_le_mul_of_nonneg_right hE (sq_nonneg E)]
  have hinv : (1+E)*E^2 ≤ 12*exp (t*E)/t^3 := by
    apply (le_div_iff₀ (pow_pos ht 3)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hfac (pow_nonneg ht.le 3),hpow]
  change exp (-β*E)*(B*(1+E)*exp z) ≤ K*E⁻¹^2
  rw [inv_pow,←div_eq_mul_inv,le_div_iff₀ (sq_pos_of_pos hpE)]
  calc
    _ = ((1+E)*E^2)*B*exp (-β*E+z) := by rw [exp_add]; ring
    _ ≤ (12*exp (t*E)/t^3)*B*exp (L-t*E) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hinv hB.le) he (exp_pos _).le (by positivity)
    _ = K := by
      rw [exp_sub]
      dsimp [K]
      field_simp

private theorem heat_envelope {B β : ℝ} (hB : 0 < B) (hβ : 0 < β) :
    ∃ K : ℝ, 0 < K ∧ ∀ E : ℝ, 1 ≤ E →
      exp (-β*E)*(B*(1+E)*exp (B*(1+E)^(1/4:ℝ)*(1+log (2+E))^3)) ≤ K*E⁻¹^2 := by
  let t := min (β/2) 1
  have ht : 0 < t := lt_min (by positivity) zero_lt_one
  obtain ⟨C,_,h⟩ := heat_envelope_quantitative hB
  exact ⟨_,by positivity,h t β ht (min_le_right ..) (by linarith [min_le_left (β/2) (1:ℝ)])⟩

private theorem charge_ge_one (J : AngularCharge) : (1:ℝ)^2 ≤ ((J:ℤ):ℝ)^2 := by
  have hj := Int.one_le_abs J.property
  have h : (1:ℝ) ≤ |((J:ℤ):ℝ)| := by exact_mod_cast hj
  simpa only [sq_abs] using pow_le_pow_left₀ zero_le_one h 2

def radiusCost (p : ℝ) (u : ℝ → ℝ) := ∫ r in Ioc (0:ℝ) 1, |r|^(-p)*u r^2

/-- One constant controls every radial eigenstate and every signed
integer charge at this heat time and moment order. -/
theorem heat_mode_cost {β p : ℝ} (hβ : 0 < β) (hp : 0 < p) :
    ∃ K : ℝ, 0 < K ∧ ∀ (J : AngularCharge) (E : ℝ) (u g : ℝ → ℝ),
      NormalizedDirichletMode (J:ℤ) E u g →
      exp (-β*E)*radiusCost p u ≤ K*E⁻¹^2 := by
  obtain ⟨B,hB,h⟩ := weighted_mode_spectral_bound_uniform (jmin := (1:ℝ)) one_ne_zero hp
  obtain ⟨K,hK,hheat⟩ := heat_envelope hB hβ
  refine ⟨K,hK,?_⟩
  intro J E u g hu
  have hE : 1 ≤ E := by linarith only [hu.energy_floor,sq_nonneg ((J:ℤ):ℝ)]
  have hbound := h (J:ℤ) (charge_ge_one J) E (zero_le_one.trans hE) u g hu.cont hu.zero hu.first hu.second
    hu.normalized _ (measurable_id.abs.pow_const (-p)) (fun r => rpow_nonneg (abs_nonneg r) _)
    (fun _ hr => inv_weight hp hr)
  exact (mul_le_mul_of_nonneg_left hbound.2 (exp_pos _).le).trans (hheat E hE)

theorem full_radial_heat_cost (b : (J : AngularCharge) → ChargedBasis J) {β p : ℝ}
    (hβ : 0 < β) (hp : 0 < p) :
    Summable (fun s : (Σ J : AngularCharge, (b J).index) =>
      exp (-β*(b s.1).energy s.2)*radiusCost p ((b s.1).u s.2)) := by
  obtain ⟨K,_,hK⟩ := heat_mode_cost hβ hp
  apply Summable.of_nonneg_of_le _ (fun s => hK s.1 _ _ _ ((b s.1).classicalMode s.2)) ((all_charges_square_trace b).mul_left K)
  intro s
  exact mul_nonneg (exp_pos _).le (integral_nonneg fun r => mul_nonneg (rpow_nonneg (abs_nonneg r) _) (sq_nonneg _))

end UV.ChargedBridge
