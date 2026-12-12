import UV.PhotonBand

/-! Total spectral weight in a bulk comparison. No commutator or
a priori finiteness of the measure is needed. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace UV.PhotonBand

variable (ρ : Measure ℝ)

def Comparison (k δ : ℝ) : Prop := ∀ x : ℝ, 0 < x →
  1 / ((1+δ)*(x+k^2)) ≤ response ρ x ∧ response ρ x ≤ 1 / ((1-δ)*(x+k^2))

private theorem fraction {x : ℕ → ℝ} (hx : Tendsto x atTop atTop)
    (s : ℝ) : Tendsto (fun n => x n * (x n+s)⁻¹) atTop (𝓝 1) := by
  have h : Tendsto (fun n => x n+s) atTop atTop := tendsto_atTop_add_const_right _ _ hx
  have v := tendsto_const_nhds (x:=(1:ℝ)) |>.sub ((tendsto_const_nhds (x:=s)).div_atTop h)
  rw [sub_zero] at v
  apply v.congr'
  filter_upwards [h.eventually (eventually_gt_atTop 0)] with n hn
  field_simp
  ring

theorem total_weight {k δ : ℝ} (hp : ∀ᵐ s ∂ρ, 0 ≤ s) (hd : 0 ≤ δ)
    (h : Comparison ρ k δ) :
    ENNReal.ofReal (1/(1+δ)) ≤ ρ univ ∧ ρ univ ≤ ENNReal.ofReal (1/(1-δ)) := by
  let x := fun n : ℕ => (n:ℝ)+1
  have hx (n) : 0<x n := by unfold x; positivity
  have xt : Tendsto x atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  let f := fun n s => ENNReal.ofReal (x n*(x n+s)⁻¹)
  have v : Tendsto (fun n => ∫⁻ s, f n s ∂ρ) atTop (𝓝 (ρ univ)) := by
    have p : ∀ᵐ s ∂ρ, Monotone fun n => f n s := by
      filter_upwards [hp] with s hs
      intro i j hij
      apply ENNReal.ofReal_le_ofReal
      have hi := hx i
      have hj := hx j
      rw [←div_eq_mul_inv,←div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
      have h' : x i ≤ x j := by unfold x;gcongr
      nlinarith
    have t : ∀ᵐ s ∂ρ, Tendsto (fun n => f n s) atTop (𝓝 1) := by
      filter_upwards with s
      simpa [f] using ENNReal.tendsto_ofReal (fraction xt s)
    simpa using lintegral_tendsto_of_tendsto_of_monotone (F:=fun _ => 1)
      (fun n => (by unfold f;fun_prop : Measurable (f n)).aemeasurable) p t
  have eq (n) : (∫⁻ s, f n s ∂ρ) = ENNReal.ofReal (x n*response ρ (x n)) := by
    have hn := hx n
    have hi : Integrable (fun s => (x n+s)⁻¹) ρ := by
      by_contra hn'
      have hz : 0 < response ρ (x n) := lt_of_lt_of_le (by positivity) (h _ hn).1
      rw [response,integral_undef hn'] at hz
      exact lt_irrefl _ hz
    rw [response,←integral_const_mul,ofReal_integral_eq_lintegral_ofReal (hi.const_mul _)
      (hp.mono (fun s hs => by positivity))]
  have t (a : ℝ) : Tendsto (fun n => ENNReal.ofReal (x n*(1/(a*(x n+k^2))))) atTop
      (𝓝 (ENNReal.ofReal (1/a))) := by
    apply ENNReal.tendsto_ofReal
    have z := (fraction xt (k^2)).div_const a
    apply z.congr
    intro n
    rw [one_div,mul_inv_rev];ring
  constructor
  · apply le_of_tendsto_of_tendsto (t (1+δ)) v
    filter_upwards with n
    rw [eq]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (h _ (hx n)).1 (hx n).le)
  · apply le_of_tendsto_of_tendsto v (t (1-δ))
    filter_upwards with n
    rw [eq]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (h _ (hx n)).2 (hx n).le)

theorem bulk_band {δ k η : ℝ} (hk : 0 < k) (he : 0 < η)
    (hp : ∀ᵐ s ∂ρ, 0 ≤ s) (hd : 0 ≤ δ) (hw : δ < 1)
    (h : Comparison ρ k δ) :
    (ρ {s | η ≤ |s/k^2-1|}).toReal ≤ (2+η)*(3+η)/η^2 * (6*δ/(1-δ^2)) := by
  have hmass := (total_weight ρ hp hd h).2
  haveI : IsFiniteMeasure ρ := ⟨hmass.trans_lt ENNReal.ofReal_lt_top⟩
  have h₁ := (h (k^2) (by positivity)).2
  have h₂ := (h (2*k^2) (by positivity)).1
  rw [show k^2+k^2=2*k^2 by ring] at h₁
  rw [show 2*k^2+k^2=3*k^2 by ring] at h₂
  apply (spectral_band ρ hk he hp hd hw h₁ h₂).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hw' := sub_pos.mpr hw
  have hm := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass
  rw [ENNReal.toReal_ofReal (by positivity)] at hm
  apply (sub_le_sub (add_le_add hm le_rfl) le_rfl).trans_eq
  rw [show 1-δ^2=(1-δ)*(1+δ) by ring]
  field_simp
  ring


/-- At η=1 the exceptional mass is at most 72δ/(1−δ²).
For δ<1/73 there is spectral weight below 2k² at every such mode. -/
theorem soft_weight {δ k : ℝ} (hk : 0 < k)
    (hp : ∀ᵐ s ∂ρ, 0 ≤ s) (hd : 0 ≤ δ) (hw : δ < 1/73)
    (h : Comparison ρ k δ) : 0 < ρ (Iio (2*k^2)) := by
  have h1 : δ < 1 := by linarith
  obtain ⟨lo,hi⟩ := total_weight ρ hp hd h
  have hfin : ρ univ ≠ ⊤ := (hi.trans_lt ENNReal.ofReal_lt_top).ne
  have lower := ENNReal.toReal_mono hfin lo
  rw [ENNReal.toReal_ofReal (by positivity)] at lower
  have upper := bulk_band ρ hk zero_lt_one hp hd h1 h
  have strict : (2+(1:ℝ))*(3+1)/1^2*(6*δ/(1-δ^2)) < 1/(1+δ) := by
    rw [show 1-δ^2=(1-δ)*(1+δ) by ring]
    have hw' := sub_pos.mpr h1
    field_simp
    linarith
  by_contra! hz
  have hs : Set.univ ⊆ Iio (2*k^2) ∪ {s : ℝ | 1 ≤ |s/k^2-1|} := by
    intro s _
    by_cases h' : s < 2*k^2
    · exact Or.inl h'
    right
    exact le_trans (by linarith [(le_div_iff₀ (sq_pos_of_pos hk)).mpr (le_of_not_gt h')] :
      1 ≤ s/k^2-1) (le_abs_self _)
  have he := (measure_mono (μ:=ρ) hs).trans (measure_union_le _ _)
  rw [le_antisymm hz (zero_le _),zero_add] at he
  exact (upper.trans_lt strict).not_ge
    (lower.trans (ENNReal.toReal_mono ((measure_mono (subset_univ _) |>.trans_lt
      (lt_top_iff_ne_top.mpr hfin)).ne) he))

theorem no_uniform_gap {δ : ℝ} (hd : 0≤δ) (hw : δ<1/73)
    (family : ℝ → Measure ℝ) (modes : Set ℝ)
    (small : ∀ b : ℝ, 0<b → ∃ k ∈ modes, 0<k ∧ 2*k^2 < b)
    (hp : ∀ k ∈ modes, ∀ᵐ s ∂family k, 0≤s)
    (h : ∀ k ∈ modes, Comparison (family k) k δ) :
    ¬ ∃ b : ℝ, 0<b ∧ ∀ k ∈ modes, family k (Iio b) = 0 := by
  rintro ⟨b,hb,gap⟩
  obtain ⟨k,hk,hk',hs⟩ := small b hb
  have p := (soft_weight _ hk' (hp _ hk) hd hw (h _ hk)).trans_le
    (measure_mono (Iio_subset_Iio hs.le))
  rw [gap _ hk] at p
  exact lt_irrefl _ p


end UV.PhotonBand
