import UV.RadialSingletLattice

/-! The positive one-mark heat integral in each base momentum slot.
The trace of an operator power requires separate spectral information. -/

noncomputable section
open MeasureTheory Set Real
open scoped ENNReal
namespace UV.RadialSinglet

def slotMass (H : ℝ → ℝ) (d z : ℝ) : ℝ≥0∞ :=
  fullGammaTraceMass (fun t => H t * exp (-(t*z))) d

private theorem short_slot_compare {d : ℝ} (hd : 2 < d) {H : ℝ → ℝ}
    (hH : HeatOrder H 2 1) :
    ∃ a b : ℝ≥0∞, a ≠ 0 ∧ b < ⊤ ∧ ∀ z ≥ 0,
      a * ENNReal.ofReal ((1+z)^(-(d-2))) ≤ gammaTraceMass (fun t => H t * exp (-(t*z))) d 0 1 ∧
      gammaTraceMass (fun t => H t * exp (-(t*z))) d 0 1 ≤ b * ENNReal.ofReal ((1+z)^(-(d-2))) := by
  have hp : 0 < d-2 := sub_pos.mpr hd
  obtain ⟨u,v,hu,hv,h⟩ := gammaTraceDensity_bounds hH (by linarith : 0 < d)
  refine ⟨ENNReal.ofReal u * directionalSchwingerLower (d-2),
    ENNReal.ofReal v * directionalSchwingerUpper (d-2),
    mul_ne_zero (ENNReal.ofReal_pos.2 hu).ne' (directionalSchwingerLower_ne_zero hp),
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top,?_⟩
  intro z hz
  let H' := fun t => H t * exp (-(t*z))
  have eqf t : gammaTraceDensity H' d t = gammaTraceDensity H d t * exp (-(t*z)) := by
    unfold gammaTraceDensity H'
    ring
  have hpnt t (ht : t ∈ Ioo (0:ℝ) 1) := h t (Ioo_subset_Ioc_self ht)
  have hle (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      u * (t^(d-2-1)*exp (-(t*z))) ≤ gammaTraceDensity H' d t ∧
      gammaTraceDensity H' d t ≤ v * (t^(d-2-1)*exp (-(t*z))) := by
    rw [eqf]
    simpa only [Nat.cast_ofNat,mul_assoc] using And.intro
      (mul_le_mul_of_nonneg_right (hpnt t ht).1 (exp_pos (-(t*z))).le)
      (mul_le_mul_of_nonneg_right (hpnt t ht).2 (exp_pos (-(t*z))).le)
  have lo : ENNReal.ofReal u * directionalSchwingerLine (d-2) z ≤ gammaTraceMass H' d 0 1 := by
    rw [directionalSchwingerLine,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_mono' measurableSet_Ioo
    intro t ht
    rw [directionalSchwingerWeight,←ENNReal.ofReal_mul hu.le]
    exact ENNReal.ofReal_le_ofReal (hle t ht).1
  have hi : gammaTraceMass H' d 0 1 ≤ ENNReal.ofReal v * directionalSchwingerLine (d-2) z := by
    rw [directionalSchwingerLine,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_mono' measurableSet_Ioo
    intro t ht
    rw [directionalSchwingerWeight,←ENNReal.ofReal_mul hv.le]
    exact ENNReal.ofReal_le_ofReal (hle t ht).2
  obtain ⟨l,r⟩ := directionalSchwingerLine_compare hp hz
  rw [mul_assoc,mul_assoc]
  exact ⟨(mul_le_mul_left' l _).trans lo,hi.trans (mul_le_mul_left' r _)⟩

/-- All proper times are included. The comparison constants are uniform in
the nonnegative squared base momentum z, including the zero mode. -/
theorem slotMass_comparison {d : ℝ} (hd : 2 < d) {H : ℝ → ℝ} (hH : HeatOrder H 2 1)
    (hLate : ∃ M : ℝ, ∀ t ∈ Ici 1, H t ≤ M) :
    ∃ a b : ℝ≥0∞, a ≠ 0 ∧ b < ⊤ ∧ ∀ z ≥ 0,
      a * ENNReal.ofReal ((1+z)^(-(d-2))) ≤ slotMass H d z ∧
      slotMass H d z ≤ b * ENNReal.ofReal ((1+z)^(-(d-2))) := by
  obtain ⟨a,b,ha,hb,h⟩ := short_slot_compare hd hH
  obtain ⟨M,hM⟩ := hLate
  let C := max 0 M
  have hC : 0 ≤ C := le_max_left _ _
  have hd' : 0 < d := by linarith
  have hΓ := Gamma_pos_of_pos hd'
  refine ⟨a,b+ENNReal.ofReal C,ha,ENNReal.add_lt_top.mpr ⟨hb,ENNReal.ofReal_lt_top⟩,?_⟩
  intro z hz
  let F := fun t => ENNReal.ofReal (gammaTraceDensity (fun s => H s * exp (-(s*z))) d t)
  let G := fun t => ENNReal.ofReal (gammaTraceDensity (fun s => exp (-(s*z))) d t)
  have bound : (∫⁻ t in Ici (1:ℝ), F t) ≤ ENNReal.ofReal C * ENNReal.ofReal ((1+z)^(-d)) := by
    rw [←gamma_mode_mass hd' hz,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply le_trans _ (lintegral_mono_set (f := fun t => ENNReal.ofReal C * G t) (Ici_subset_Ioi.mpr (zero_lt_one : (0:ℝ) < 1)))
    apply setLIntegral_mono' measurableSet_Ici
    intro t ht
    have ht' : 0 < t := zero_lt_one.trans_le ht
    dsimp only [F,G]
    rw [←ENNReal.ofReal_mul hC]
    apply ENNReal.ofReal_le_ofReal
    have hw : 0 ≤ t^(d-1)*exp (-t)/Gamma d := by positivity
    calc
      _ ≤ t^(d-1)*exp (-t)/Gamma d * (C * exp (-(t*z))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ((hM t ht).trans (le_max_right _ _)) (exp_pos _).le) hw
      _ = _ := by unfold gammaTraceDensity; ring
  have hpow := rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right hz : 1 ≤ 1+z)
    (by linarith : -d ≤ -(d-2))
  obtain ⟨hs,hs'⟩ := h z hz
  constructor
  · exact hs.trans (lintegral_mono_set (f := F) Ioo_subset_Ioi_self)
  · change (∫⁻ t in Ioi 0, F t) ≤ _
    rw [←Ioo_union_Ici_eq_Ioi (by norm_num : (0:ℝ) < 1),add_mul]
    exact (lintegral_union_le F _ _).trans (add_le_add hs'
      (bound.trans (mul_le_mul_left' (ENNReal.ofReal_le_ofReal hpow) _)))

/-- Exact lattice summability of the powers of the one-mark slot masses.
Identifying Schatten traces of the radial operator involves a different power. -/
theorem slotMass_power_sum {d c : ℝ} (hd : 2 < d) (hc : 0 < c) {j : ℕ} (hj : 0 < j)
    {H : ℝ → ℝ} (hH : HeatOrder H 2 1) (hLate : ∃ M : ℝ, ∀ t ∈ Ici 1, H t ≤ M) :
    (∑' k : Fin 4 → ℤ, (slotMass H d (c*∑ i,(k i:ℝ)^2))^j) < ⊤ ↔ 2 < (j:ℝ)*(d-2) := by
  obtain ⟨a,b,ha,hb,hslot⟩ := slotMass_comparison hd hH hLate
  let z := fun k : Fin 4 → ℤ => c*∑ i,(k i:ℝ)^2
  have hz k : 0 ≤ z k := mul_nonneg hc.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  let F := fun k => ENNReal.ofReal ((1+z k)^((j:ℝ)*(2-d)))
  have he k : ENNReal.ofReal ((1+z k)^(-(d-2)))^j = F k := by
    have hpos : 0 ≤ 1+z k := by linarith [hz k]
    rw [←ENNReal.ofReal_pow (rpow_nonneg hpos _) _,←rpow_mul_natCast hpos]
    dsimp only [F]
    rw [show -(d-2)*(j:ℝ) = (j:ℝ)*(2-d) by ring]
  have hp k := hslot (z k) (hz k)
  have lower : a^j * ∑' k, F k ≤ ∑' k, (slotMass H d (z k))^j := by
    rw [←ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun k => by simpa only [mul_pow,he] using pow_le_pow_left' (hp k).1 j
  have upper : (∑' k, (slotMass H d (z k))^j) ≤ b^j * ∑' k, F k := by
    rw [←ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun k => by simpa only [mul_pow,he] using pow_le_pow_left' (hp k).2 j
  rw [←cycle_lattice_threshold hd hc hj]
  change _ ↔ (∑' k, F k) < ⊤
  constructor
  · intro hfin
    by_contra htop
    have ht : (∑' k,F k) = ⊤ := top_unique (not_lt.mp htop)
    rw [ht,ENNReal.mul_top (pow_ne_zero _ ha)] at lower
    exact hfin.not_ge lower
  · exact fun hf => upper.trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top hb) hf)

/-- At four transits the scalar bound fails at one mark and succeeds
for every cycle length of at least two marks. -/
theorem slotMass_at_four {c : ℝ} (hc : 0 < c) {j : ℕ} (hj : 0 < j)
    {H : ℝ → ℝ} (hH : HeatOrder H 2 1) (hLate : ∃ M : ℝ, ∀ t ∈ Ici 1, H t ≤ M) :
    (∑' k : Fin 4 → ℤ, (slotMass H 4 (c*∑ i,(k i:ℝ)^2))^j) < ⊤ ↔ 2 ≤ j := by
  rw [slotMass_power_sum (by norm_num : (2:ℝ) < 4) hc hj hH hLate]
  norm_num
  omega

end UV.RadialSinglet
