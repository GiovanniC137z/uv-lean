import UV.PairPlaneMixedExtended
import UV.PairPlaneMixedRoot

/-! Absolute integrability jointly in proper time, the original simplex variables, interpolation fractions and the charged loop momentum. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.PairPlane.Rooted

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.ThermalPair.Duhamel UV.BoxLimit.Source
open UV.ChargedWord hiding degree heat cost term weight
open scoped Matrix.Norms.L2Operator
variable {j n d : ℕ}
variable {δ : Type} [Fintype δ]
    (T : Momentum →ₗᵢ[ℝ] WilsonBallSpace δ) (L m : ℝ)

def joint (d : ℕ) (a : Axes n) (q : Wave n) (x : ℝ × Point j n) :=
  ((W d L x.1 / (2*x.1) : ℝ) : ℂ) * extended T L m a q x

theorem joint_meas (d : ℕ) (a : Axes n) (q : Wave n) (j : ℕ) :
    Measurable (joint (j:=j) T L m d a q) := by
  have hw := W_measurable d L
  unfold joint
  exact Measurable.mul (by fun_prop) (extended_meas T L m a q j)

theorem joint_integrable (d : ℕ) (hn : 2 ≤ n) (hL : 0 < L) (hm : 0 < m)
    (a : Axes n) (q : Wave n) (j : ℕ) :
    Integrable (joint T L m d a q) (dt.prod (ambient j n)) := by
  have hmj := joint_meas T L m d a q j
  refine ⟨hmj.aestronglyMeasurable,?_⟩
  unfold HasFiniteIntegral
  rw [lintegral_prod _ hmj.enorm.aemeasurable]
  by_cases hj : j ≤ n
  · refine lt_of_le_of_lt ?_ (proper_time T L m d hn hL hm a q)
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hh : 0 < t := ht
    have hw := (W_le d hL hh).1
    have he : ‖((W d L t / (2*t) : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (W d L t / (2*t)) := by
      rw [←ofReal_norm_eq_enorm,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    simp only [joint,enorm_mul,he]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,extended_section]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f:=fun r =>
      ∫⁻ x, ‖eval T L m a q t x‖ₑ ∂law r n t) (fun _ _ => zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))) (zero_le _)
  · have he (x : ℝ × Point j n) : joint T L m d a q x = 0 := by
      simp [joint,extended,eval,Set.indicator,higher_absent T L m a q _ _ _ (not_le.mp hj)]
    simp [he]

end UV.PairPlane.Rooted
