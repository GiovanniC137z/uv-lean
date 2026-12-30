import UV.AngularDensityTest

/-! The sharp joint duration threshold, with the two one-sided versions.
All constants precede the duration data. Zero angular visits are excluded. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology
namespace UV.DurationCorner

variable {n : ℕ}

open UV.AngularWord UV.ExpandedNormalWord

def price (S : NormalWordSpectra) (p : Fin (n+1) → ℝ) (s : Fin (n+1) → ℤ)
    (ρ : (Fin (n+1) → ℝ) → ℝ≥0∞) (d : ℝ) :=
  ∫⁻ u in box n d, allCharged S p s u * ρ u

def Above (β : Fin (n+1) → ℝ) (d : ℝ) (ρ : (Fin (n+1) → ℝ) → ℝ≥0∞) :=
  ∃ C : ℝ, 0<C ∧ ∀ᵐ u ∂volume.restrict (box n d), ρ u ≤ ENNReal.ofReal C * power β u

def Below (β : Fin (n+1) → ℝ) (d : ℝ) (ρ : (Fin (n+1) → ℝ) → ℝ≥0∞) :=
  ∃ c : ℝ, 0<c ∧ ∀ᵐ u ∂volume.restrict (box n d), ENNReal.ofReal c * power β u ≤ ρ u

theorem combine {C F D : ℝ} (hC : 0<C) (hF : 0<F) (_hD : 0<D) (x : ℝ≥0∞) :
    ENNReal.ofReal (C*F)*(ENNReal.ofReal D*x) = ENNReal.ofReal (C*D*F)*x := by
  rw [←mul_assoc,←ENNReal.ofReal_mul (mul_pos hC hF).le,mul_right_comm C F D]

theorem duration_tests {p : Fin (n+1) → ℝ} (hp : ∀ i,0≤p i)
    (s : Fin (n+1) → ℤ) :
    ∃ d₀ : ℝ,0<d₀ ∧ ∀ d∈Ioc 0 d₀, ∀ (S : NormalWordSpectra)
      (β : Fin (n+1) → ℝ), (∀ i,0<β i) → ∀ ρ,
      (Above β d ρ → critical (∑ i,p i) < ∑ i,β i → price S p s ρ d < ⊤) ∧
      (Below β d ρ → price S p s ρ d < ⊤ → critical (∑ i,p i) < ∑ i,β i) := by
  obtain ⟨c,C,δ,hc,hC,hδ,H⟩ := small_time_equivalence hp s
  have hn : 0 < (n:ℝ)+1 := by positivity
  refine ⟨min δ 1/((n:ℝ)+1),by positivity,fun d hd S β hβ ρ => ?_⟩
  have hd' := (le_div_iff₀ hn).mp hd.2
  rw [mul_comm] at hd'
  have hd1 := hd'.trans (min_le_right _ _)
  have he (u) (hu : u∈box n d) := H S u (fun i => (mem_box.mp hu i).1)
    ((duration_bound hu).trans (hd'.trans (min_le_left _ _)))
  have ht (u) (hu : u∈box n d) :=
    F_pos (∑ i,p i) (Finset.sum_pos (fun i _ => (mem_box.mp hu i).1) Finset.univ_nonempty)
  constructor
  · rintro ⟨D,hD,h⟩ hb
    apply upper_test (mul_pos hC hD) hβ hd.1 hd1 _ hb
    filter_upwards [ae_restrict_mem (box_meas _ _),h] with u hu h0
    exact (mul_le_mul' (he u hu).2 h0).trans_eq (combine hC (ht u hu) hD _)
  rintro ⟨D,hD,h⟩ hf
  apply lower_test (mul_pos hc hD) hβ hd.1 _ hf
  filter_upwards [ae_restrict_mem (box_meas _ _),h] with u hu h0
  exact (combine hc (ht u hu) hD _).symm.le.trans (mul_le_mul' (he u hu).1 h0)

theorem angular_duration_iff {p : Fin (n+1) → ℝ} (hp : ∀ i,0≤p i)
    (s : Fin (n+1) → ℤ) :
    ∃ d₀ : ℝ,0<d₀ ∧ ∀ d∈Ioc 0 d₀, ∀ (S : NormalWordSpectra)
      (β : Fin (n+1) → ℝ), (∀ i,0<β i) → ∀ ρ, Above β d ρ → Below β d ρ →
      (price S p s ρ d < ⊤ ↔ max 1 (((∑ i,p i)+3)/8) < ∑ i,β i) := by
  obtain ⟨d₀,hd₀,H⟩ := duration_tests hp s
  refine ⟨d₀,hd₀,fun d hd S β hβ ρ h₁ h₂ => ?_⟩
  have h := H d hd S β hβ ρ
  exact ⟨h.2 h₂,h.1 h₁⟩

end UV.DurationCorner
