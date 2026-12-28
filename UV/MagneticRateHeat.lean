import UV.ZeroCollarImproper
import UV.ZeroFieldProduct
import UV.ThermalDuhamelBochner
import UV.ThermalDuhamelIntegralTrace

/-! The normal heat on the complete periodic mode space. The zero time
limit is strong. Operator norm continuity is used only at positive times. -/

noncomputable section
open Real Set Filter MeasureTheory UV.ContinueNormalHolonomy UV.QuarticTrace
open scoped Topology ENNReal InnerProductSpace
namespace UV.HorizontalField

set_option maxHeartbeats 1200000


abbrev NOp := ModeSpace →L[ℂ] ModeSpace

theorem mode_countable : Countable ModeIndex := by
  have h := (canonical_trace zero_lt_one).summable.countable_support
  apply Set.countable_univ_iff.mp
  exact h.mono fun i _ => (exp_pos _).ne'

theorem heat_zero : normalModeHeat 0=1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext i
  rw [normalModeHeat_entry le_rfl]
  simp

theorem heat_add {t s : ℝ} (ht : 0≤t) (hs : 0≤s) :
    normalModeHeat (t+s)=normalModeHeat t*normalModeHeat s := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext i
  rw [normalModeHeat_entry (add_nonneg ht hs),ContinuousLinearMap.mul_apply,
    normalModeHeat_entry ht,normalModeHeat_entry hs,add_mul,neg_add,exp_add,
    Complex.ofReal_mul,mul_assoc]

open UV.ThermalPair.Duhamel in
theorem heat_op_cont : ContinuousOn normalModeHeat (Ioi 0) := by
  have h (i : ModeIndex) : 0≤modeRate i+0 := by simpa using (modeRate_pos i).le
  refine (show ContinuousOn (spectralHeat modes modeRate) (Ioi 0) from
    fun _ ht => (spectralHeat_continuousAt modes modeRate le_rfl h ht).continuousWithinAt).congr ?_
  intro t ht
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext i
  have hh := spectralHeat_repr modes modeRate le_rfl h (le_of_lt ht) i x
  simp only [←HilbertBasis.repr_apply_apply,neg_mul] at hh
  rw [normalModeHeat_entry (le_of_lt ht)]
  exact hh.symm

abbrev mult (t : ℝ) := periodicTrace shiftBasis t 0

theorem mult_nonneg {t : ℝ} (ht : 0<t) : 0≤mult t :=
  (tsum_nonneg fun i => exp_nonneg (-t*modeRate i)).trans_eq (canonical_trace ht).tsum_eq

theorem mult_antitone {s t : ℝ} (hs : 0<s) (hst : s≤t) : mult t ≤ mult s :=
  periodic_time_le shiftBasis hs hst 0

open UV.ThermalPair.Duhamel in
theorem heat_nuclear_cost {t : ℝ} (ht : 0<t) :
    NuclearCost ModeIndex (normalModeHeat t) (mult t) := by
  have h := canonical_trace ht
  rw [show mult t = _ from h.tsum_eq.symm]
  exact heat_nuclear modes _ _ _ (heat_on_mode ht) h.summable

end UV.HorizontalField
