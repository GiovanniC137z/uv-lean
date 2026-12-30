import UV.LogBall

/-! Uniform cubic boundary error and exact physical coefficient in the cumulative count of scaled reciprocal modes. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
open UV.HeatLinkDeterminant UV.HeatLinkMarks
namespace UV.LogProfile
local notation "V" => OSFourSpace
variable {a m δ σ R L κ r : ℝ}



def error (B : ℝ) := 1+4*B+6*B^2+4*B^3+B^4

theorem growth (hR : 0≤R) {B : ℝ} (hB : 0≤B) :
    (R+B)^4 - R^4 ≤ error B * (1+R^3) ∧ R^4-(R-B)^4 ≤ error B * (1+R^3) := by
  have one : 1 ≤ 1+R^3 := le_add_of_nonneg_right (by positivity)
  have two : R ≤ 1+R^3 := by
    rcases le_total R 1 with h|h
    · exact h.trans one
    exact le_add_of_nonneg_of_le zero_le_one (by simpa using pow_le_pow_right₀ h (show 1≤3 by decide))
  have three : R^2 ≤ 1+R^3 := by
    rcases le_total R 1 with h|h
    · exact (pow_le_one₀ hR h).trans one
    exact le_add_of_nonneg_of_le zero_le_one (pow_le_pow_right₀ h (by decide))
  have H : (R+B)^4 - R^4 ≤ error B * (1+R^3) := by
    unfold error
    linarith only [one, mul_le_mul_of_nonneg_left two (by positivity : 0≤B^3),
      mul_le_mul_of_nonneg_left three (sq_nonneg B), mul_le_mul_of_nonneg_left one (sq_nonneg (B^2)),hB]
  exact ⟨H,by linarith only [H,sq_nonneg (B*R),sq_nonneg (B^2)]⟩

theorem boundary (b : NormalReciprocalBasis) :
    ∃ C : ℝ, 0<C ∧ ∀ R, 0≤R →
    |count b R - R^4*(π^2/2)/cellVolume b| ≤ C*(1+R^3) := by
  obtain ⟨B,hB,H⟩ := cells b
  have hp : 0<π^2/2 := by positivity
  have hb := cellVolume_pos b
  refine ⟨error B*(π^2/2)/cellVolume b,by unfold error; positivity,fun R hR => ?_⟩
  have hc : 0 ≤ count b R := by unfold count; positivity
  have h := H R hR
  have g := growth hR hB
  have hn : 0 ≤ cellVolume b*count b R := mul_nonneg hb.le hc
  rw [abs_le,div_mul_eq_mul_div]
  constructor
  · rw [←neg_div]
    rcases le_total B R with h'|h'
    · field_simp
      linarith only [h.2 h',mul_le_mul_of_nonneg_right g.2 hp.le]
    have hlt : R^4≤error B*(1+R^3) := by
      have hbe : B ≤ error B := by
        unfold error
        nlinarith only [sq_nonneg B,show 0≤B^3 by positivity,sq_nonneg (B^2),hB]
      calc
        _ = R*R^3 := by ring
        _ ≤ _ := mul_le_mul (h'.trans hbe) (le_add_of_nonneg_left zero_le_one)
          (by positivity) (hB.trans hbe)
    field_simp
    linarith only [hn,mul_le_mul_of_nonneg_right hlt hp.le]
  field_simp
  linarith only [h.1,mul_le_mul_of_nonneg_right g.1 hp.le]

end UV.LogProfile
