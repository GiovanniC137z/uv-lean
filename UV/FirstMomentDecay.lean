import UV.FirstMomentScale

/-! An exponentially small pointwise covariance error forces both the mass and first-moment limits. No finite spectral moment is assumed. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology
namespace UV.SpectralMoment

variable {ρ : Measure ℝ} {a z : ℝ}

def close (ρ : Measure ℝ) (a : ℝ) := ∃ K : ℝ, 0≤K ∧
  ∀ᶠ z : ℝ in atTop, |G ρ z-z⁻¹| ≤ K*z⁻¹*exp (-2*a*√z)

theorem sharp (ha : 0<a) (h : close ρ a) :
    Tendsto (loss ρ) atTop (𝓝 0) := by
  obtain ⟨K,_,H⟩ := h
  have ht := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (2*a)
    (by positivity)).comp (show Tendsto Real.sqrt atTop atTop from by
      simp_rw [show Real.sqrt = fun x => x^(1/2:ℝ) from funext Real.sqrt_eq_rpow]
      exact tendsto_rpow_atTop (by norm_num))).const_mul K
  rw [mul_zero] at ht
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [H,eventually_gt_atTop (0:ℝ)] with z hz hp
  rw [Real.norm_eq_abs,loss,abs_mul,abs_of_nonneg (sq_nonneg _),abs_sub_comm]
  apply (mul_le_mul_of_nonneg_left hz (sq_nonneg z)).trans_eq
  rw [Function.comp_apply,Real.rpow_two,Real.sq_sqrt hp.le,neg_mul]
  field_simp

theorem unit (ha : 0<a) (h : close ρ a) :
    Tendsto (fun z => z*G ρ z) atTop (𝓝 1) := by
  have ht := ((sharp ha h).div_atTop tendsto_id).const_sub 1
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
  simp only [loss,id_eq]
  field_simp
  ring

theorem unit_mass (ha : 0<a) (h : close ρ a)
    (hp : ∀ᵐ s ∂ρ, 0≤s) (hi : ∀ z : ℝ,0<z → Integrable (fun s => 1/(z+s)) ρ) :
    ρ univ=1 := by
  have ht := (ENNReal.tendsto_ofReal (unit ha h))
  rw [ENNReal.ofReal_one] at ht
  refine tendsto_nhds_unique (scaledPositiveSpectralCovariance_limit ρ hp) (ht.congr' ?_)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
  exact (scaledPositiveSpectralCovariance_real ρ hp hz (hi z hz)).symm

theorem first_moment (ha : 0<a) (h : close ρ a)
    (hp : ∀ᵐ s ∂ρ, 0≤s) (hi : ∀ z : ℝ,0<z → Integrable (fun s => 1/(z+s)) ρ) :
    ρ univ=1 ∧ moment ρ=0 ∧
    (∀ z : ℝ,0<z → (∫ s,z*s/(z+s) ∂ρ)=loss ρ z) ∧
    Tendsto (fun z : ℝ => ∫ s,z*s/(z+s) ∂ρ) atTop (𝓝 0) ∧
    Tendsto (loss ρ) atTop (𝓝 0) := by
  have hm := unit_mass ha h hp hi
  have ht := sharp ha h
  have he := ENNReal.tendsto_ofReal ht
  rw [ENNReal.ofReal_zero] at he
  refine ⟨hm,tendsto_nhds_unique (moment_limit hp hm) he,fun _ hz => (ratio hp hm hz).2,
    ht.congr' ?_,ht⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
  exact (ratio hp hm hz).2.symm

theorem forces_free (ha : 0<a) (h : close ρ a)
    (hp : ∀ᵐ s ∂ρ, 0≤s) (hi : ∀ z : ℝ,0<z → Integrable (fun s => 1/(z+s)) ρ) :
    ρ=Measure.dirac (0:ℝ) ∧ ∀ z,0<z → G ρ z=z⁻¹ := by
  obtain ⟨hm,he,_⟩ := first_moment ha h hp hi
  have hz : ∀ᵐ s ∂ρ,s=0 := by
    have hn := (lintegral_eq_zero_iff (by fun_prop : Measurable (ENNReal.ofReal))).mp he
    filter_upwards [hp,hn] with s hs hh
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp hh) hs
  have hρ : ρ=Measure.dirac (0:ℝ) := by
    ext S hS
    rw [Measure.dirac_apply' _ hS]
    by_cases hs : 0 ∈ S
    · rw [Set.indicator_of_mem hs,← show ρ univ=(1 : ℝ→ℝ≥0∞) 0 from hm]
      exact measure_congr (hz.mono fun s e => by apply propext;change s∈S ↔ s∈univ;simp [e,hs])
    · rw [Set.indicator_of_notMem hs,←measure_empty (μ:=ρ)]
      exact measure_congr (hz.mono fun s e => by apply propext;change s∈S ↔ s∈ (∅ : Set ℝ);simp [e,hs])
  exact ⟨hρ,fun _ _ => by simp [G,hρ]⟩

end UV.SpectralMoment
