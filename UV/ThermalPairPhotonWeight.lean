import UV.RevisionSpectrumRigidity
import Mathlib.MeasureTheory.Measure.Real

/-! Squared-frequency weight of a unit transverse mode. All resolvent
hypotheses are imposed only at the nonzero Matsubara frequencies. -/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace UV.ThermalPair

/-- Eliminate the mixed current-photon covariance. The contact in the
first oscillator equation is one and the contact in the second is zero. -/
theorem oscillator_dyson {x k c G mixed χ : ℝ} (hx : 0 < x)
    (hA : (x+k^2)*G = 1-c*mixed) (hJ : (x+k^2)*mixed = -c*χ) :
    G = (x+k^2)⁻¹ + c^2*((x+k^2)⁻¹)^2*χ := by
  have hpos := add_pos_of_pos_of_nonneg hx (sq_nonneg k)
  field_simp [hpos.ne']
  linear_combination (x+k^2)*hA - c*hJ

theorem sampled_dyson_strict {x k c G χ : ℝ} (hx : 0 < x) (hc : c ≠ 0) (hχ : 0 < χ)
    (hG : G = (x+k^2)⁻¹ + c^2*((x+k^2)⁻¹)^2*χ) : (x+k^2)⁻¹ < G := by
  rw [hG]
  have hpos := add_pos_of_pos_of_nonneg hx (sq_nonneg k)
  exact lt_add_of_pos_right _ (mul_pos (mul_pos (sq_pos_of_ne_zero hc) (sq_pos_of_pos (inv_pos.mpr hpos))) hχ)

/-- Markov’s inequality for the soft photon frequency window. Strictly positive
squared frequency excludes the static sector. -/
theorem low_energy_fraction (ρ : Measure ℝ) {k : ℝ} (hk : k ≠ 0)
    (hm : ρ univ = 1) (hs : ∀ᵐ s ∂ρ, 0 < s) (hI : Integrable (fun s : ℝ => s) ρ)
    (hE : ∫ s, s ∂ρ = k^2) :
    ∀ Λ : ℝ, 1 < Λ → 1-(Λ^2)⁻¹ ≤ ρ.real (Ioc 0 (Λ^2*k^2)) := by
  have hnonneg := hs.mono fun s h => le_of_lt h
  letI : IsProbabilityMeasure ρ := ⟨hm⟩
  intro Λ hΛ
  let b := Λ^2*k^2
  have hkpos := sq_pos_of_ne_zero hk
  have hΛpos : 0 < Λ^2 := sq_pos_of_pos (by linarith)
  have hb : 0 < b := mul_pos hΛpos hkpos
  have hmark := mul_meas_ge_le_integral_of_nonneg hnonneg hI b
  rw [hE] at hmark
  have hsub : ρ.real (Ioi b) ≤ ρ.real {s : ℝ | b ≤ s} :=
    ENNReal.toReal_mono (measure_ne_top ρ _) (measure_mono (show Ioi b ⊆ Ici b from Ioi_subset_Ici_self))
  have htail : ρ.real (Ioi b) ≤ (Λ^2)⁻¹ := by
    apply (mul_le_mul_iff_right₀ hb).mp
    calc
      b * ρ.real (Ioi b) ≤ k^2 := (mul_le_mul_of_nonneg_left hsub hb.le).trans hmark
      _ = b*(Λ^2)⁻¹ := by dsimp [b]; field_simp
  have hsame : Ioc 0 b =ᵐ[ρ] (Ioi b)ᶜ := by
    filter_upwards [hs] with s h
    apply propext
    change (0 < s ∧ s ≤ b) ↔ ¬ b < s
    simp [h]
  rw [show ρ.real (Ioc 0 b) = ρ.real (Ioi b)ᶜ from congrArg ENNReal.toReal (measure_congr hsame),
    measureReal_compl measurableSet_Ioi, measureReal_univ_eq_one]
  linarith

/-- Starting from a positive transition measure, the two oscillator
equations and decay of the current response imply both sum rules and
the fraction of weight below Λ times the mode wave number. -/
theorem sampled_weight (ρ : Measure ℝ) (k c : ℝ) (hk : k ≠ 0)
    (hs : ∀ᵐ s ∂ρ, 0 < s) (x χ mixed : ℕ → ℝ)
    (hx : ∀ n, 0 < x n) (hmono : Monotone x) (htop : Tendsto x atTop atTop)
    (hi : ∀ n, Integrable (fun s : ℝ => (x n+s)⁻¹) ρ)
    (hχ : Tendsto χ atTop (𝓝 0))
    (hA : ∀ n, (x n+k^2)*(∫ s, (x n+s)⁻¹ ∂ρ) = 1-c*mixed n)
    (hJ : ∀ n, (x n+k^2)*mixed n = -c*χ n) :
    ρ univ = 1 ∧ Integrable (fun s : ℝ => s) ρ ∧ (∫ s, s ∂ρ) = k^2 ∧
    ∀ Λ : ℝ, 1 < Λ → 1-(Λ^2)⁻¹ ≤ ρ.real (Ioc 0 (Λ^2*k^2)) := by
  have hlim := ((RevisionSpectrum.normalizedKernel_tendsto hx htop (k^2) (sq_nonneg k)).pow 2).mul
    (hχ.const_mul (c^2))
  simp only [one_pow,mul_zero] at hlim
  have he : Tendsto (fun n => (x n)^2*((∫ s, (x n+s)⁻¹ ∂ρ)-(x n+k^2)⁻¹)) atTop (𝓝 0) := by
    apply hlim.congr
    intro n
    rw [oscillator_dyson (hx n) (hA n) (hJ n),div_eq_mul_inv]
    ring
  have hnonneg := hs.mono fun s h => le_of_lt h
  obtain ⟨hm,hI,hE⟩ := RevisionSpectrum.sampled_photon_first_moment ρ _ (sq_nonneg k)
    hnonneg x hx hmono htop hi he
  refine ⟨hm,hI,hE,?_⟩
  exact low_energy_fraction ρ hk hm hs hI hE

/-- The nonzero positive bosonic squared frequencies provide exactly the
monotone unbounded sequence used above. Negative frequencies give the
same squares. -/
theorem matsubara_samples {β : ℝ} (hβ : 0 < β) :
    let x := fun n : ℕ => ((2*Real.pi/β)*((n:ℝ)+1))^2
    (∀ n, 0 < x n) ∧ Monotone x ∧ Tendsto x atTop atTop := by
  dsimp only
  have h : 0 < 2*Real.pi/β := by positivity
  refine ⟨fun n => by positivity, ?_, ?_⟩
  · intro i j hij
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      (add_le_add_right (Nat.cast_le.mpr hij) _) h.le) _
  · have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop
    exact (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp (ht.const_mul_atTop h)

end UV.ThermalPair
