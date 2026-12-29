import UV.OpticalEndpointInteriorBinomial

/-! Vanishing on an initial time interval forces vanishing at a strictly later time. The proof uses only the heat semigroup and the centered spectral bound. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace InteriorHeat

theorem integer_heat {h : ℝ} (hh : 0<h) {k : ℕ} (hk : 0<k) :
    neutralFriedrichsHeat h^k=neutralFriedrichsHeat (k*h) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h0 : k=0
    · simp [h0]
    rw [pow_succ,ih (by omega),Nat.cast_succ,add_mul,one_mul,
      neutral_friedrichs_heat_semigroup (mul_pos (by exact_mod_cast Nat.pos_of_ne_zero h0) hh) hh]

theorem extend_element {T : ℝ} (ht : 0<T) (u v : RadialL2) (h0 : ⟪u,v⟫=0)
    (h : ∀ t : ℝ, 0<t → t≤3*T/4 → ⟪u,neutralFriedrichsHeat t v⟫=0) :
    ⟪u,neutralFriedrichsHeat T v⟫=0 := by
  have b : ∀ᶠ n : ℕ in atTop,
      ‖⟪u,neutralFriedrichsHeat T v⟫‖ ≤ (81/128:ℝ)^n * (‖u‖*‖v‖) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    let d := T/(4*n)
    have hd : 0<d := by unfold d; positivity
    have hstep : ((4*n:ℕ):ℝ)*d=T := by
      dsimp [d]
      push_cast
      field_simp
    have e : neutralFriedrichsHeat d^(4*n)=neutralFriedrichsHeat T := by
      rw [integer_heat hd (by omega),hstep]
    rw [←e]
    apply binomial_decay (centered_heat hd)
    intro i hi
    by_cases h₀ : i=0
    · simpa [h₀] using h0
    have ip : 0 < i := Nat.pos_of_ne_zero h₀
    rw [integer_heat hd ip]
    apply h _ (mul_pos (by exact_mod_cast ip) hd)
    refine (mul_le_mul_of_nonneg_right (show (i:ℝ)≤((3*n:ℕ):ℝ) by exact_mod_cast hi) hd.le).trans ?_
    push_cast at hstep ⊢
    linarith
  have g := (tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(81/128:ℝ)) (by norm_num)
    (by norm_num)).mul_const (‖u‖*‖v‖)
  rw [zero_mul] at g
  exact norm_le_zero_iff.mp (ge_of_tendsto g b)

end InteriorHeat

end UV.OpticalMoment
