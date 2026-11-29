import UV.RadialSingletProperTime

/-! Full proper-time mass, including the exponential tail, and the exact
four-dimensional base momentum sum used in the cyclic trace test. -/

noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal
namespace UV.RadialSinglet

def fullGammaTraceMass (H : ℝ → ℝ) (d : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (gammaTraceDensity H d t)

private theorem gamma_tail_finite {H : ℝ → ℝ} {T d : ℝ} (hT : 0 < T) (hd : 0 < d)
    (htail : ∃ M : ℝ, ∀ t ∈ Ici T, H t ≤ M) :
    (∫⁻ t in Ici T, ENNReal.ofReal (gammaTraceDensity H d t)) < ⊤ := by
  obtain ⟨M,hM⟩ := htail
  have hΓ := Gamma_pos_of_pos hd
  let B := max 0 M / Gamma d
  let G := fun t : ℝ => exp (-t) * t^(d-1)
  have hg : IntegrableOn G (Ioi 0) := GammaIntegral_convergent hd
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] G := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (exp_pos _).le (rpow_nonneg ht.le _)
  have hm : (∫⁻ t in Ioi 0, ENNReal.ofReal (G t)) < ⊤ := by
    rw [←ofReal_integral_eq_lintegral_ofReal hg hn]
    exact ENNReal.ofReal_lt_top
  have hB : 0 ≤ B := div_nonneg (le_max_left _ _) hΓ.le
  calc
    _ ≤ ∫⁻ t in Ici T, ENNReal.ofReal B * ENNReal.ofReal (G t) := by
      apply setLIntegral_mono' measurableSet_Ici
      intro t ht
      rw [←ENNReal.ofReal_mul hB]
      apply ENNReal.ofReal_le_ofReal
      have hw := div_nonneg (mul_nonneg (rpow_nonneg (hT.trans_le ht).le (d-1)) (exp_pos (-t)).le) hΓ.le
      calc
        gammaTraceDensity H d t ≤ t^(d-1)*exp (-t)/Gamma d * max 0 M :=
          mul_le_mul_of_nonneg_left ((hM t ht).trans (le_max_right _ _)) hw
        _ = B * G t := by dsimp [G,B]; ring
    _ = ENNReal.ofReal B * ∫⁻ t in Ici T, ENNReal.ofReal (G t) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal B * ∫⁻ t in Ioi 0, ENNReal.ofReal (G t) :=
      mul_le_mul_left' (lintegral_mono_set (fun _ ht => hT.trans_le ht : Ici T ⊆ Ioi 0)) _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm

private theorem finite_with_tail (F : ℝ → ℝ≥0∞) {T : ℝ} (hT : 0 < T)
    (htail : (∫⁻ t in Ici T, F t) < ⊤) :
    (∫⁻ t in Ioi 0, F t) < ⊤ ↔ (∫⁻ t in Ioo 0 T, F t) < ⊤ := by
  constructor
  · exact fun hf => (lintegral_mono_set (f := F) Ioo_subset_Ioi_self).trans_lt hf
  · intro hshort
    rw [←Ioo_union_Ici_eq_Ioi hT]
    exact (lintegral_union_le F _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hshort,htail⟩)

theorem fullGammaTraceMass_lt_top_iff {H : ℝ → ℝ} {p : ℕ} {T d : ℝ}
    (h : HeatOrder H p T) (hT : 0 < T) (hd : 0 < d)
    (htail : ∃ M : ℝ, ∀ t ∈ Ici T, H t ≤ M) :
    fullGammaTraceMass H d < ⊤ ↔ (p : ℝ) < d :=
  (finite_with_tail _ hT (gamma_tail_finite hT hd htail)).trans (gammaTraceMass_lt_top_iff h hT hd)

theorem torusTrace_antitone {c : ℝ} (hc : 0 < c) : AntitoneOn (torusTrace c) (Ioi 0) := by
  intro s hs t ht hst
  exact ((contact_gaussian_sum (mul_pos hc ht)).1).tsum_le_tsum
    (fun k => exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg (mul_le_mul_of_nonneg_left hst hc.le))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))) ((contact_gaussian_sum (mul_pos hc hs)).1)

private def sqMode (k : Fin 4 → ℤ) : ℝ := ∑ i, (k i : ℝ)^2

private theorem sqMode_nonneg (k : Fin 4 → ℤ) : 0 ≤ sqMode k :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The exact normalized Gamma integral for one nonnegative squared momentum. -/
theorem gamma_mode_mass {d z : ℝ} (hd : 0 < d) (hz : 0 ≤ z) :
    (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (gammaTraceDensity
      (fun s => exp (-(s*z))) d t)) = ENNReal.ofReal ((1+z)^(-d)) := by
  let rate := 1+z
  have hRate : 0 < rate := add_pos_of_pos_of_nonneg zero_lt_one hz
  have hΓ := Gamma_pos_of_pos hd
  have hi : IntegrableOn (fun t : ℝ => t^(d-1)*exp (-(rate*t))) (Ioi 0) := by
    simpa only [rpow_one,neg_mul] using integrableOn_rpow_mul_exp_neg_mul_rpow
      (p := 1) (s := d-1) (by linarith : -1 < d-1) le_rfl hRate
  have eqf (t : ℝ) : gammaTraceDensity (fun s => exp (-(s*z))) d t =
      (Gamma d)⁻¹ * (t^(d-1)*exp (-(rate*t))) := by
    unfold gammaTraceDensity
    rw [show -(rate*t) = -t + (-(t*z)) by dsimp [rate]; ring, exp_add]
    ring
  simp_rw [eqf]
  rw [←ofReal_integral_eq_lintegral_ofReal (hi.const_mul _) ?_,integral_const_mul,
    integral_rpow_mul_exp_neg_mul_Ioi hd hRate,one_div,inv_rpow hRate.le,←rpow_neg hRate.le]
  · congr 1
    field_simp
    rfl
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (inv_nonneg.mpr hΓ.le) (mul_nonneg (rpow_nonneg ht.le _) (exp_pos _).le)

/-- Mellin integration commutes with the full positive lattice sum. -/
theorem latticePower_mass {d c : ℝ} (hd : 0 < d) (hc : 0 < c) :
    (∑' k : Fin 4 → ℤ, ENNReal.ofReal ((1+c*∑ i, (k i : ℝ)^2)^(-d))) =
      fullGammaTraceMass (torusTrace c) d := by
  let f := fun (k : Fin 4 → ℤ) (t : ℝ) => ENNReal.ofReal (gammaTraceDensity
    (fun s => exp (-(c*s)*sqMode k)) d t)
  have hm (k) : Measurable (f k) := by dsimp [f,gammaTraceDensity]; fun_prop
  change (∑' k, ENNReal.ofReal ((1+c*sqMode k)^(-d))) = _
  have hmode (k : Fin 4 → ℤ) : ENNReal.ofReal ((1+c*sqMode k)^(-d)) =
      ∫⁻ t in Ioi (0:ℝ), f k t := by
    simpa only [f,gammaTraceDensity,neg_mul,mul_left_comm c,mul_assoc] using
      (gamma_mode_mass hd (mul_nonneg hc.le (sqMode_nonneg k))).symm
  simp_rw [hmode]
  change (∑' k, ∫⁻ t in Ioi (0:ℝ), f k t) = _
  rw [←lintegral_tsum (fun k => (hm k).aemeasurable)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hs := (contact_gaussian_sum (mul_pos hc ht)).1
  have hΓ := Gamma_pos_of_pos hd
  have ht' : 0 < t := ht
  let w := t^(d-1)*exp (-t)/Gamma d
  have hw : 0 ≤ w := by dsimp [w]; positivity
  change (∑' k, ENNReal.ofReal (w * exp (-(c*t)*sqMode k))) = ENNReal.ofReal (w * torusTrace c t)
  simp_rw [ENNReal.ofReal_mul hw]
  unfold torusTrace sqMode
  rw [ENNReal.tsum_mul_left,ENNReal.ofReal_tsum_of_nonneg (fun _ => (exp_pos _).le) hs]

/-- Sharp threshold on the full base lattice for the model slot weight of a
j-mark radial cycle. No photon integration or trace-power identity is assumed. -/
theorem cycle_lattice_threshold {d c : ℝ} (hd : 2 < d) (hc : 0 < c) {j : ℕ} (hj : 0 < j) :
    (∑' k : Fin 4 → ℤ, ENNReal.ofReal ((1+c*∑ i, (k i : ℝ)^2)^((j:ℝ)*(2-d)))) < ⊤ ↔
      2 < (j:ℝ)*(d-2) := by
  have hp := mul_pos (Nat.cast_pos.2 hj : 0 < (j:ℝ)) (sub_pos.2 hd)
  rw [show (j:ℝ)*(2-d) = -((j:ℝ)*(d-2)) by ring,latticePower_mass hp hc]
  have hT := shortTime_pos hc
  simpa using fullGammaTraceMass_lt_top_iff (torus_heat_order hc) hT hp
    ⟨torusTrace c (shortTime c),fun t ht => torusTrace_antitone hc hT (hT.trans_le ht) ht⟩

end UV.RadialSinglet
