import UV.AxialHeatDrop
import UV.AxialChargedShift

/-! The complete angular heat trace has infinite negative symmetric second difference at every fixed positive time. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace UV.AxialGreen

open UV.CollarEigenmode UV.ExpandedNeutralRadial UV.RoughCurvature UV.QuarticTrace
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
local notation "μ" => radialMeasure
local notation "J" => Ioc (0:ℝ) 1
local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure,volume_Ioc]⟩
variable {r s d b z w t v : ℝ}

variable {α β : Type} {a : ℝ}


theorem all_pairs (B : Channels) (ht : 0<t) (a : ℝ) :
    HasSum (fun j : ℤ => pair t j a)
      (periodicTrace B t a+periodicTrace B t (-a)-2*periodicTrace B t 0) := by
  have he (b : ℝ) : HasSum (fun j : ℤ => H t (j-b)) (periodicTrace B t b) := by
    rw [periodic_eq B ht]
    exact (heat_summable radialFamily ht b).hasSum
  simpa only [sub_zero,pair] using ((he a).add (he (-a))).sub ((he 0).mul_left 2)

theorem paired_upper (B : Channels) (ht : 0<t) (ha : |a|≤1/2) :
    periodicTrace B t a+periodicTrace B t (-a)-2*periodicTrace B t 0 ≤
      pair t 0 a+allowance t*a^2*weightSum := by
  have h := (Real.summable_one_div_int_pow.mpr (by decide : 1<2)).hasSum.mul_left (allowance t*a^2)
  refine hasSum_le ?_ (all_pairs B ht a) ((hasSum_ite_eq (0:ℤ) (pair t 0 a)).add h)
  intro j
  by_cases e : j=0
  · simp [e]
  simpa only [if_neg e,zero_add] using nonzero_pair ht (int_lower e) ha

theorem heat_cusp (B : Channels) (ht : 0<t) :
    Tendsto (fun a => (periodicTrace B t a+periodicTrace B t (-a)-2*periodicTrace B t 0)/a^2)
      (𝓝[≠] 0) atBot := by
  obtain ⟨c,hc,h⟩ := neutral_drop ht
  have he := (tendsto_inv_nhdsGT_zero.comp
    (tendsto_abs_nhdsNE_zero (G:=ℝ))).const_mul_atTop_of_neg (neg_lt_zero.mpr hc)
  have hg := tendsto_atBot_add_const_right _ (allowance t*weightSum) he
  refine tendsto_atBot_mono' _ ?_ hg
  filter_upwards [small,h] with a ha h'
  refine (div_le_div_of_nonneg_right
    ((paired_upper B ht ha.2).trans (add_le_add h' le_rfl)) (sq_nonneg a)).trans_eq ?_
  have hp := abs_pos.mpr ha.1
  dsimp only [Function.comp_def]
  rw [←sq_abs a]
  field_simp

end UV.AxialGreen
