import UV.ContinueFiveBallOpticalHeat

/-! The external Euclidean transfer is strictly positive. Consequently,
one can prove the absolute changes of order directly, without a separate
spectral-gap premise on the boundary phase. Keep the Feynman weight h
inside the majorant to get the integrable large-time tail 1/t². -/
noncomputable section
open Set Real Filter MeasureTheory MeasureTheory.Measure
open scoped Topology
namespace UV.ParityFinish
variable {b : ℝ → ℝ} {N X t ε : ℝ}

theorem heat_measurable (hb : Measurable b) : Measurable (parityHeatPhase b) := by
  have h : Measurable (fun p : ℝ×ℝ => b p.2 * exp (-p.1*p.2)) := by fun_prop
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem heat_bound (_hb : Measurable b) (hN : ∀ v, |b v| ≤ N) (ht : 0 < t) :
    ‖parityHeatPhase b t‖ ≤ N / t := by
  have hi := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ht) 0).const_mul N
  have he (v : ℝ) : ‖b v * exp (-t*v)‖ ≤ N * exp (-t*v) := by
    rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (hN _) (exp_pos _).le
  apply (norm_integral_le_of_norm_le hi (ae_of_all _ he)).trans_eq
  rw [integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr ht),mul_zero,exp_zero]
  ring

def heatIntegrand (b : ℝ → ℝ) (X : ℝ) (t u : ℝ) :=
  parityFeynman u * exp (-t*(parityFeynman u*X)) * parityHeatPhase b t

theorem heat_tail (hb : Measurable b) (hN : ∀ v, |b v| ≤ N) (hX : 0 < X)
    (ht : 0 < t) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    ‖heatIntegrand b X t u‖ ≤ (N / X) * t ^ (-2:ℝ) := by
  have hh := (parity_feynman_bounds hu).1
  have hd : parityFeynman u * exp (-t*(parityFeynman u * X)) ≤ 1 / (t*X) := by
    rw [neg_mul,exp_neg,←div_eq_mul_inv]
    apply (div_le_div_iff₀ (exp_pos _) (mul_pos ht hX)).mpr
    linarith [add_one_le_exp (t*(parityFeynman u*X))]
  rw [heatIntegrand,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ parityFeynman u * _)]
  refine (mul_le_mul hd (heat_bound hb hN ht) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [rpow_neg ht.le,rpow_two]
  field_simp

theorem heat_int (hb : Measurable b) (hN : ∀ v, |b v| ≤ N) (hX : 0 < X)
    (he : 0 < ε) :
    Integrable (fun p : ℝ × ℝ => heatIntegrand b X p.1 p.2)
      ((volume.restrict (Ioi ε)).prod (volume.restrict (Ioo 0 1))) := by
  have hp := heat_measurable hb
  have hm : Measurable (fun p : ℝ × ℝ => heatIntegrand b X p.1 p.2) := by
    unfold heatIntegrand parityFeynman
    fun_prop
  let μ := volume.restrict (Ioo (0:ℝ) 1)
  let τ := volume.restrict (Ioi ε)
  have hi := ((integrableOn_Ioi_rpow_of_lt (a := (-2:ℝ)) (by norm_num) he).const_mul
    (N/X)).mul_prod (integrable_const (1:ℝ) (μ:=μ))
  apply hi.mono' hm.aestronglyMeasurable
  have h : ∀ᵐ p ∂τ.prod μ, p ∈ Ioi ε ×ˢ Ioo (0:ℝ) 1 := by
    rw [ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioi.prod measurableSet_Ioo)]
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with u hu using ⟨ht,hu⟩
  filter_upwards [h] with p hp
  simp only [mul_one]
  exact heat_tail hb hN hX (he.trans hp.1) hp.2

theorem heat_form (ht : 0 < t) :
    parityHeatPolarization b X t = ∫ u in Ioo 0 1, heatIntegrand b X t u := by
  have h (u) : parityFeynman u * exp (-t*(parityFeynman u*X))*(t*parityHeatPhase b t) =
      t * heatIntegrand b X t u := by unfold heatIntegrand; ring
  simp only [parityHeatPolarization,h,integral_const_mul,mul_div_cancel_left₀ _ ht.ne']

theorem heat_cutoff (hb : Measurable b) (hN : ∀ v, |b v| ≤ N) (hX : 0 < X)
    (he : 0 < ε) :
    IntegrableOn (parityHeatPolarization b X) (Ioi ε) ∧
    (∫ t in Ioi ε, parityHeatPolarization b X t) = parityProperCutoff b ε X := by
  have hi := heat_int hb hN hX he
  have ha : parityHeatPolarization b X =ᵐ[volume.restrict (Ioi ε)]
      fun t => ∫ u in Ioo 0 1, heatIntegrand b X t u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs using heat_form (he.trans hs)
  refine ⟨hi.integral_prod_left.congr ha.symm,?_⟩
  rw [integral_congr_ae ha]
  refine (integral_integral_swap hi).trans ?_
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  simp only [heatIntegrand,mul_assoc (parityFeynman u),integral_const_mul,
    parity_laplace_resolvent_fibre hb hN he (mul_pos (parity_feynman_bounds hu).1 hX)]

theorem heat_growth (hb : Measurable b) (hN : ∀ v, |b v| ≤ N) (hX : 0 < X)
    (he : 0 < ε) (h₁ : ε ≤ 1) :
    |∫ t in Ioi ε, parityHeatPolarization b X t| ≤
      N * log (ε⁻¹) + |∫ t in Ioi 1, parityHeatPolarization b X t| := by
  have hi := (heat_cutoff hb hN hX he).1
  have hs := hi.mono_set (Ioc_subset_Ioi_self (b:=(1:ℝ)))
  have hu : ∀ x∈uIcc ε 1, x ≠ 0 := fun x hx => (he.trans_le ((uIcc_of_le h₁) ▸ hx).1).ne'
  have ht : ContinuousOn (fun s:ℝ => s⁻¹) (uIcc ε 1) := continuousOn_id.inv₀ hu
  have hl : |∫ t in Ioc ε 1, parityHeatPolarization b X t| ≤ N*log (ε⁻¹) := by
    rw [←Real.norm_eq_abs]
    apply (norm_integral_le_of_norm_le (ht.intervalIntegrable.const_mul N).1 ?_).trans_eq
    · rw [←intervalIntegral.integral_of_le h₁, intervalIntegral.integral_const_mul,
        integral_inv_of_pos he zero_lt_one,one_div]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hp := he.trans ht.1
    rw [heat_form hp]
    apply (norm_integral_le_of_norm_le_const (C:=N/t) _).trans_eq
    · simp [Real.volume_real_Ioo,div_eq_mul_inv]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    obtain ⟨hf,hf'⟩ := parity_feynman_bounds hu
    rw [heatIntegrand,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ parityFeynman u * _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ hf' (exp_pos _).le
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.le)
        (by positivity))))).trans (heat_bound hb hN hp)
  rw [← Ioc_union_Ioi_eq_Ioi h₁, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hs
    (heat_cutoff hb hN hX zero_lt_one).1]
  exact (abs_add_le ..).trans (add_le_add hl le_rfl)

end UV.ParityFinish
