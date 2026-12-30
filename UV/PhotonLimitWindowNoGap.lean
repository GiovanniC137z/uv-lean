import UV.PhotonLimitWindowMass

/-! For any set of modes approaching zero the comparison rules out a common strictly positive gap, with a lower mass that is independent of momentum. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.PhotonBand.Window

set_option maxHeartbeats 1500000

open UV.PhotonBand

variable {δ k B : ℝ}

theorem below (ρ : Measure ℝ) (hk : 0 < k) (hp : ∀ᵐ s ∂ρ, 0 ≤ s)
    (hd : 0 ≤ δ) (hw : δ < 1) (h : Comparison ρ k δ)
    (he : k^2 ≤ ratio δ * B) :
    floorMass δ ≤ ρ.real (Ioo 0 B) := by
  have hs : window (ratio δ) (k^2) ⊆ Ioo 0 B := by
    have h1 := ratio_pos hd hw
    intro s h2
    exact ⟨(mul_pos h1 (sq_pos_of_pos hk)).trans h2.1,
      h2.2.trans_le ((div_le_iff₀ h1).mpr (by rwa [mul_comm B]))⟩
  have hu := (total_weight ρ hp hd h).2
  haveI : IsFiniteMeasure ρ := ⟨hu.trans_lt ENNReal.ofReal_lt_top⟩
  exact (central ρ hk hp hd hw h).trans (measureReal_mono hs)

theorem gapless {ι : Type*} (k : ι → ℝ) (ρ : ι → Measure ℝ)
    (hd : 0 ≤ δ) (hw : δ < 1) (soft : ∀ r : ℝ, 0 < r → ∃ i, 0 < k i ∧ (k i)^2 < r)
    (hp : ∀ i, ∀ᵐ s ∂ρ i, 0 ≤ s) (h : ∀ i, Comparison (ρ i) (k i) δ) :
    ¬ ∃ B : ℝ, 0 < B ∧ ∀ i, ρ i (Ioo 0 B) = 0 := by
  rintro ⟨B,hB,hz⟩
  obtain ⟨i,hi,he⟩ := soft _ (mul_pos (ratio_pos hd hw) hB)
  have hl := (floor_pos hd).trans_le (below _ hi (hp i) hd hw (h i) he.le)
  simp [Measure.real,hz] at hl

end UV.PhotonBand.Window
