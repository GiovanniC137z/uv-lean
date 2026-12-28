import UV.OpticalEndpointInfiniteProfile

/-! Endpoint allocation for the two independent spanning trees. A closed end pays the bounded cost even if the other end is open. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace ContinuousLoop

def limit (δ : ℝ) := 1+(δ⁻¹)^2

theorem limit_one (δ : ℝ) : 1≤limit δ := le_add_of_nonneg_right (sq_nonneg _)

theorem tail_le {h r : ℝ} (hh : 0<h) (hr : 1<r) : tail h r≤1 := by
  have p : 0<r := one_pos.trans hr
  have a : r⁻¹≤1 := inv_le_one_of_one_le₀ hr.le
  have b : r^(-1-h)≤1 := Real.rpow_le_one_of_one_le_of_nonpos hr.le (by linarith)
  exact mul_le_one₀ (pow_le_one₀ (by positivity) a) (by positivity) b

theorem hard_low {r δ : ℝ} (p : 0<r) (a : r≤1) (d : 0<δ) (h : ℝ) (s i : Bool)
    (g : i=true→s=false ∨ δ≤r) :
    low s r^2 ≤ if i then limit δ else cap h r := by
  split
  · rename_i e
    rcases g e with rfl|u
    · simpa [low] using limit_one δ
    have w : (r⁻¹)^2≤(δ⁻¹)^2 := pow_le_pow_left₀ (by positivity) (inv_anti₀ d u) _
    cases s
    · simpa [low] using limit_one δ
    · exact w.trans (le_add_of_nonneg_left zero_le_one)
  · rw [cap,if_pos a]
    cases s
    · simp only [low,Bool.false_eq_true,if_false,one_pow]
      exact one_le_pow₀ (one_le_inv₀ p |>.mpr a)
    · exact le_rfl

theorem spatial_caps {h r δ : ℝ} (hh : 0<h) (hr : 0≤r) (hd : 0<δ)
    (s d i j : Bool) (a : i=true→s=false ∨ δ≤r) (b : j=true→d=false ∨ δ≤r) :
    price h s d r^2 ≤ (if i then limit δ else cap h r)*(if j then limit δ else cap h r) := by
  have l := zero_le_one.trans (limit_one δ)
  have c := cap_nn h hr
  rw [price]
  split
  · norm_num only [zero_pow (by decide:2≠0)];split_ifs <;> positivity
  rename_i ne
  split
  · rename_i e
    rw [mul_pow]
    exact mul_le_mul (hard_low (hr.lt_of_ne (Ne.symm ne)) e hd h s i a)
      (hard_low (hr.lt_of_ne (Ne.symm ne)) e hd h d j b) (sq_nonneg _)
      (by split <;> assumption)
  · rename_i e
    have t := (tail_le hh (lt_of_not_ge e)).trans (limit_one δ)
    have f (k : Bool) : tail h r ≤ if k then limit δ else cap h r := by
      split; exact t;rw [cap,if_neg e]
    rw [sq]
    exact mul_le_mul (f i) (f j) (by unfold tail;positivity) (by split <;> assumption)

end ContinuousLoop

end UV.OpticalMoment
