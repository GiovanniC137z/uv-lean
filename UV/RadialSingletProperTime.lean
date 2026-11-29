import UV.RadialSingletCritical

/-! Sharp short-proper-time convergence and logarithmic divergence of the
positive Gamma-weighted trace on the locked Euclidean four-torus. -/

noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal
namespace UV.RadialSinglet

def gammaTraceDensity (H : ℝ → ℝ) (d t : ℝ) : ℝ :=
  t ^ (d-1) * exp (-t) / Gamma d * H t

/-- The nonnegative extended integral retains the divergent value at the endpoint. -/
def gammaTraceMass (H : ℝ → ℝ) (d ε T : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioo ε T, ENNReal.ofReal (gammaTraceDensity H d t)

theorem gammaTraceDensity_bounds {H : ℝ → ℝ} {p : ℕ} {T d : ℝ}
    (h : HeatOrder H p T) (hd : 0 < d) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ t ∈ Ioc (0 : ℝ) T,
      a * t ^ (d-p-1) ≤ gammaTraceDensity H d t ∧
      gammaTraceDensity H d t ≤ b * t ^ (d-p-1) := by
  obtain ⟨u,v,hu,hv,hH⟩ := h
  have hΓ := Gamma_pos_of_pos hd
  refine ⟨exp (-T)/Gamma d*u,v/Gamma d,by positivity,by positivity,?_⟩
  intro t ht
  obtain ⟨hl,hh⟩ := hH t ht
  have hp := rpow_pos_of_pos ht.1 (d-1)
  have hpow : t ^ (d - p - 1) = t ^ (d-1) / t ^ p := by
    rw [show d - p - 1 = (d-1)-(p:ℝ) by ring,rpow_sub ht.1,rpow_natCast]
  have h₁ := mul_le_mul (exp_le_exp.mpr (neg_le_neg ht.2)) hl (div_pos hu (pow_pos ht.1 _)).le (exp_pos _).le
  have h₂ := mul_le_mul (exp_le_one_iff.mpr (neg_nonpos.mpr ht.1.le)) hh
    ((div_pos hu (pow_pos ht.1 _)).le.trans hl) zero_le_one
  rw [hpow]
  unfold gammaTraceDensity
  constructor
  · calc
      _ = (t ^ (d-1) / Gamma d) * (exp (-T) * (u / t^p)) := by ring
      _ ≤ _ := by convert mul_le_mul_of_nonneg_left h₁ (div_pos hp hΓ).le using 1; ring
  · calc
      _ = (t ^ (d-1) / Gamma d) * (exp (-t) * H t) := by ring
      _ ≤ (t ^ (d-1) / Gamma d) * (1 * (v / t^p)) := mul_le_mul_of_nonneg_left h₂ (div_pos hp hΓ).le
      _ = _ := by ring

private theorem mass_sandwich {H f : ℝ → ℝ} {a b d ε T : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ t ∈ Ioo ε T, a*f t ≤ gammaTraceDensity H d t ∧ gammaTraceDensity H d t ≤ b*f t) :
    ENNReal.ofReal a * (∫⁻ t in Ioo ε T, ENNReal.ofReal (f t)) ≤ gammaTraceMass H d ε T ∧
    gammaTraceMass H d ε T ≤ ENNReal.ofReal b * (∫⁻ t in Ioo ε T, ENNReal.ofReal (f t)) := by
  unfold gammaTraceMass
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  constructor
  · apply setLIntegral_mono' measurableSet_Ioo
    intro t ht
    rw [←ENNReal.ofReal_mul ha]
    exact ENNReal.ofReal_le_ofReal (h t ht).1
  · apply setLIntegral_mono' measurableSet_Ioo
    intro t ht
    rw [←ENNReal.ofReal_mul hb]
    exact ENNReal.ofReal_le_ofReal (h t ht).2

theorem gammaTraceMass_lt_top_iff {H : ℝ → ℝ} {p : ℕ} {T d : ℝ}
    (h : HeatOrder H p T) (hT : 0 < T) (hd : 0 < d) :
    gammaTraceMass H d 0 T < ⊤ ↔ (p : ℝ) < d := by
  obtain ⟨a,b,ha,hb,hD⟩ := gammaTraceDensity_bounds h hd
  obtain ⟨hl,hh⟩ := mass_sandwich ha.le hb.le
    (fun t (ht : t ∈ Ioo (0:ℝ) T) => hD t (Ioo_subset_Ioc_self ht))
  change ENNReal.ofReal a * directionalEndpointMass (d-p) T ≤ _ at hl
  change _ ≤ ENNReal.ofReal b * directionalEndpointMass (d-p) T at hh
  constructor
  · intro hm
    by_contra hpd
    rw [directionalEndpointMass_eq hT,if_neg (by simpa only [sub_pos] using hpd),
      ENNReal.mul_top (ENNReal.ofReal_pos.2 ha).ne'] at hl
    exact hm.not_ge hl
  · intro hpd
    exact hh.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((directionalEndpointMass_lt_top_iff hT).2 (sub_pos.2 hpd)))

/-- At the borderline the cutoff trace is squeezed between fixed positive
multiples of log(T/ε) on every strictly positive cutoff interval. -/
theorem gammaTraceMass_critical_log {H : ℝ → ℝ} {p : ℕ} {T : ℝ}
    (h : HeatOrder H p T) (hp : 0 < (p : ℝ)) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ ε ∈ Ioc (0 : ℝ) T,
      ENNReal.ofReal a * ENNReal.ofReal (log (T/ε)) ≤ gammaTraceMass H p ε T ∧
      gammaTraceMass H p ε T ≤ ENNReal.ofReal b * ENNReal.ofReal (log (T/ε)) := by
  obtain ⟨a,b,ha,hb,hD⟩ := gammaTraceDensity_bounds h hp
  refine ⟨a,b,ha,hb,?_⟩
  intro ε hε
  have hT := hε.1.trans_le hε.2
  have hi : IntervalIntegrable (fun t : ℝ => t⁻¹) volume ε T :=
    (continuousOn_id.inv₀ (fun t ht => (hε.1.trans_le ((uIcc_of_le hε.2) ▸ ht).1).ne')).intervalIntegrable
  have he : (∫⁻ t in Ioo ε T, ENNReal.ofReal t⁻¹) = ENNReal.ofReal (log (T/ε)) := by
    rw [←ofReal_integral_eq_lintegral_ofReal (hi.1.mono_set Ioo_subset_Ioc_self) ?_,
      ←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hε.2,integral_inv_of_pos hε.1 hT]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact inv_nonneg.mpr (hε.1.trans ht.1).le
  rw [←he]
  apply mass_sandwich ha.le hb.le
  intro t ht
  simpa only [sub_self,zero_sub,rpow_neg_one] using hD t ⟨hε.1.trans ht.1,ht.2.le⟩

/-- The two critical powers use the same complete four-torus momentum sum
and the same Gamma clock. Only the angular space of the diagonal changes. -/
theorem normal_trace_thresholds {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    {Krad Kall : ℝ → ℝ → ℝ} (hr : DiagonalBounds Krad radialProfile)
    (ha : DiagonalBounds Kall (fun t _ => (t ^ 124)⁻¹)) :
    (gammaTraceMass (fun t => torusTrace c t * radialTrace Krad t) d 0 (shortTime c) < ⊤ ↔ 4 < d) ∧
    (gammaTraceMass (fun t => torusTrace c t * radialTrace Kall t) d 0 (shortTime c) < ⊤ ↔ 126 < d) := by
  constructor
  · simpa using gammaTraceMass_lt_top_iff (torus_normal_heat_order hc (singlet_heat_order hr)) (shortTime_pos hc) hd
  · simpa using gammaTraceMass_lt_top_iff (torus_normal_heat_order hc (full_angular_heat_order ha)) (shortTime_pos hc) hd

end UV.RadialSinglet
