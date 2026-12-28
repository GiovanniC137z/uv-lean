import UV.ZeroCollarPeriodic
import UV.ZeroCollarAsymptotic

/-! The periodic scalar result with no heat representation hypothesis. The inner sum is the diagonal trace of the radial Friedrichs semigroup. The outer sum runs over every shifted integer. -/

noncomputable section
open Real Set Filter MeasureTheory UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped NNReal Topology InnerProductSpace
namespace UV.QuarticTrace

set_option maxHeartbeats 1200000

open UV.ContinueNormalHolonomy

abbrev Channels := (d : ℝ) → Channel d

variable (B : Channels) {t a : ℝ}

def channelSum (t a : ℝ) (j : ℤ) := ∑' i,heatEntry (B ((j:ℝ)-a)) t i

def periodicTrace (t a : ℝ) := ∑' j,channelSum B t a j

def traceLoss (a t : ℝ) := periodicTrace B t 0-periodicTrace B t a

theorem full_sum (ht : 0<t) (a : ℝ) :
    HasSum (channelSum B t a) (angular (heat radialFamily t) a) := by
  have he : channelSum B t a=sample (heat radialFamily t) a := by
    funext j
    exact (channel_trace radialFamily (B ((j:ℝ)-a)) ht).tsum_eq
  rw [he]
  exact (heat_summable radialFamily ht a).hasSum

theorem periodic_eq (ht : 0<t) (a : ℝ) :
    periodicTrace B t a=angular (heat radialFamily t) a :=
  (full_sum B ht a).tsum_eq

theorem relative_eq (ht : 0<t) (a : ℝ) : traceLoss B a t=relative radialFamily t a := by
  rw [traceLoss,periodic_eq B ht,periodic_eq B ht]
  rfl

theorem integral_holonomy (ht : 0<t) (m : ℤ) :
    periodicTrace B t m=periodicTrace B t 0 := by
  rw [periodic_eq B ht,periodic_eq B ht]
  simpa only [zero_add] using angular_period (heat radialFamily t) 0 m

theorem quartic_holonomy (ha : ∀ m : ℤ,a≠(m:ℝ)) :
    Tendsto (fun t : ℝ => t^(3/8:ℝ)*traceLoss B a t)
      (𝓝[>] 0) (𝓝 (quarticHolonomyConstant a)) ∧
    0<quarticHolonomyConstant a ∧
    ∀ T : ℝ,0<T → ¬IntegrableOn (fun t => traceLoss B a t/t) (Ioc 0 T) := by
  have h : Tendsto (fun t : ℝ => t^(3/8:ℝ)*traceLoss B a t)
      (𝓝[>] 0) (𝓝 (quarticHolonomyConstant a)) := by
    apply (relative_limit radialFamily ha).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [relative_eq B ht]
  exact ⟨h,quarticHolonomyConstant_positive ha,
    fun _ hT => quarticRelativeProperTime_not_integrable ha hT h⟩

end UV.QuarticTrace