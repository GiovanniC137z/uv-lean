import UV.AngularShellLower
import UV.AngularBottomIntegral
import UV.AngularSmallUpper

/-! The three short-time regimes, uniform in all duration fractions and
independent of the spectral bases. Every fixed word has its own constants. -/

noncomputable section
open Real Filter MeasureTheory Set
open UV.CollarEigenmode UV.ChargedBridge UV.ExpandedRadialOperator UV.ExpandedPositiveHeatGreen
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped RealInnerProductSpace Topology ENNReal
open UV.ChargedSurvival UV.ExpandedNormalWord
namespace UV.AngularWord

local notation "R" => Ioc (0:ℝ) 1
local notation "μ" => radialMeasure
local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure,volume_Ioc]⟩

variable {n : ℕ}

theorem shift_bound (s : Fin (n+1) → ℤ) : ∃ m : ℕ, ∀ i, |s i| ≤ m := by
  refine ⟨∑ i,(s i).natAbs, fun i => ?_⟩
  rw [←Int.natCast_natAbs]
  exact_mod_cast Finset.single_le_sum (f:=fun i => (s i).natAbs)
    (fun i _ => Nat.zero_le _) (Finset.mem_univ i)

theorem small_time_equivalence {p : Fin (n+1) → ℝ} (hp : ∀ i,0≤p i)
    (s : Fin (n+1) → ℤ) :
    ∃ c C δ : ℝ, 0<c ∧ 0<C ∧ 0<δ ∧ ∀ (S : NormalWordSpectra)
      (u : Fin (n+1) → ℝ), (∀ i,0<u i) → ∑ i,u i ≤ δ →
      ENNReal.ofReal (c*F (∑ i,p i) (∑ i,u i)) ≤ allCharged S p s u ∧
      allCharged S p s u ≤ ENNReal.ofReal (C*F (∑ i,p i) (∑ i,u i)) := by
  let P := ∑ i,p i
  have hP : 0≤P := Finset.sum_nonneg fun i _ => hp i
  obtain ⟨m,hm⟩ := shift_bound s
  let L := stretch n m
  have hL : 0<L := zero_lt_one.trans_le (stretch_ge _ _)
  obtain ⟨c,hc,H⟩ := shell_floor hL P
  have hB := bottomCost_pos P
  have hR := radius_pos hL
  let r := min (radius L) 1
  have hr : 0<r := lt_min hR zero_lt_one
  refine ⟨bottomCost P*c, maxCost n P,r^8,mul_pos hB hc,maxCost_pos n hP,
    pow_pos hr 8,fun S u hu hδ => ?_⟩
  let t := ∑ i,u i
  have ht : 0<t := Finset.sum_pos (fun i _ => hu i) Finset.univ_nonempty
  let a := t^((↑(8:ℕ):ℝ)⁻¹)
  have ha0 : 0<a := rpow_pos_of_pos ht _
  have he : ∑ i,u i = a^8 := (rpow_inv_natCast_pow ht.le (by decide : (8:ℕ)≠0)).symm
  have har : a≤r := le_of_pow_le_pow_left₀ (by decide : (8:ℕ)≠0) hr.le (he ▸ hδ)
  have ha : a∈R := ⟨ha0,har.trans (min_le_right _ _)⟩
  rw [he]
  refine ⟨?_,small_time_upper S s hp hu ha he⟩
  refine le_trans ?_ (bottom_integral S hm hp hu ha he)
  refine le_trans ?_ (mul_le_mul' le_rfl (H a ha (har.trans (min_le_left _ _))))
  have ht0 := pow_pos ha0 8
  rw [←ENNReal.ofReal_mul (mul_nonneg hB.le (inv_nonneg.mpr ht0.le)),F_face _ ha0]
  apply ENNReal.ofReal_le_ofReal
  change bottomCost P*c*((a^8)⁻¹*face P a) ≤ _
  exact le_of_eq (by ring)

end UV.AngularWord
