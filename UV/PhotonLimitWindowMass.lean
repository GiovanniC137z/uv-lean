import UV.PhotonLimitWindowIntegral

/-! An absolute amount of spectral weight at the soft scale for every comparison parameter below one. The relative interval widens when the upper comparison degenerates. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.PhotonBand.Window

set_option maxHeartbeats 1500000

open UV.PhotonBand

variable (ρ : Measure ℝ) {δ k a : ℝ}

def ratio (δ : ℝ) := (1-δ)/(12*(1+δ))
def floorMass (δ : ℝ) := 1/(4*(1+δ))

theorem ratio_pos (hd : 0 ≤ δ) (hw : δ < 1) : 0 < ratio δ :=
  div_pos (sub_pos.mpr hw) (by positivity)

theorem ratio_lt_one (hd : 0 ≤ δ) : ratio δ < 1 := by
  rw [ratio,div_lt_iff₀ (by positivity)]
  linarith

theorem floor_pos (hd : 0 ≤ δ) : 0 < floorMass δ := by
  unfold floorMass; positivity

theorem raw (hk : 0 < k) (ha : 0 < a) (hp : ∀ᵐ s ∂ρ, 0 ≤ s)
    (hd : 0 ≤ δ) (hw : δ < 1) (h : Comparison ρ k δ) :
    1/(2*(1+δ)) - 3*a/(1-δ) ≤ ρ.real (window a (k^2)) := by
  have hw' := sub_pos.mpr hw
  have hmass := (total_weight ρ hp hd h).2
  haveI : IsFiniteMeasure ρ := ⟨hmass.trans_lt ENNReal.ofReal_lt_top⟩
  have hm : ρ.real univ ≤ 1/(1-δ) := by
    simpa only [Measure.real,ENNReal.toReal_ofReal (by positivity : 0 ≤ 1/(1-δ))]
      using ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass
  have lower : 1/(2*(1+δ)) ≤ k^2 * response ρ (k^2) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h (k^2) (by positivity)).1 (sq_nonneg k))
    field_simp;ring
  have upper : 2*(a*k^2)* response ρ (a*k^2) ≤ 2*a/(1-δ) := by
    apply (mul_le_mul_of_nonneg_left (h (a*k^2) (by positivity)).2
      (by positivity : 0 ≤ 2*(a*k^2))).trans
    field_simp
    nlinarith [mul_nonneg ha.le (sq_nonneg k)]
  have h0 := lower.trans (integrated ρ (sq_pos_of_pos hk) ha hp)
  have h1 := h0.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hm ha.le)) upper)
  exact sub_le_iff_le_add.mpr (h1.trans_eq (by ring))

theorem central (hk : 0 < k) (hp : ∀ᵐ s ∂ρ, 0 ≤ s)
    (hd : 0 ≤ δ) (hw : δ < 1) (h : Comparison ρ k δ) :
    floorMass δ ≤ ρ.real (window (ratio δ) (k^2)) := by
  have hp' := sub_pos.mpr hw
  refine le_trans (le_of_eq ?_) (raw ρ hk (ratio_pos hd hw) hp hd hw h)
  unfold floorMass ratio
  field_simp;ring

end UV.PhotonBand.Window
