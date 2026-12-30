import UV.MovingSeamMaxWall

/-! The L² cost of a smooth wall barrier and of its spatial derivative both tend to zero in the charged marginal. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.MovingChargedDepth.Maximal

set_option maxHeartbeats 1300000

variable {s x y z v r R : ℝ}
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ExpandedNeutralRadial
open scoped ComplexInnerProductSpace
open UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed UV.OpticalMoment
open UV.SectorPlane UV.NeutralTipPair UV.NeutralTipCharge UV.OpticalCurrentCone
open UV.OpticalMoment.Hopping
open ProbabilityTheory RadialCut
attribute [local instance] RadialCut.lawProb
variable {j : Gap.Sector} {a : Hopping.Free j} (f : Hopping.Profile a)
    (M : Model false) {T : ℝ}
variable {φ σ : ℝ → ℝ} {ε F η τ : ℝ}
variable {t : ℝ}

local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure]⟩

theorem barrier_mean (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hi : ∀ᵐ r ∂μ, r ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun n => ∫ r, (barrier n).H.f r ∂μ) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ:=μ)
    (F:=fun n => (barrier n).H.f) (f:=fun _ => 0) (fun _ => 1)
    (fun n => (barrier_c n).aestronglyMeasurable) (integrable_const _)
    (fun n => by
      filter_upwards [hi] with r hr
      simpa only [Real.norm_of_nonneg ((barrier n).H.nn r)] using barrier_small n hr)
    (hi.mono (fun _ hr => barrier_zero hr))
  simpa only [integral_zero] using h

theorem barrier_moment :
    Tendsto (fun n => moment f.marginalLaw (barrier n).H.f 2) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (barrier_mean _ (charged_interior f)) (fun _ => moment_nn ..) ?_
  intro n
  refine integral_mono_of_nonneg (ae_of_all _ (fun _ => Real.rpow_nonneg (abs_nonneg _) _))
    ((test_small _).integrable _) ?_
  filter_upwards [charged_interior f] with r hr
  simp only [Real.rpow_two,sq_abs]
  exact sq_le ((barrier n).H.nn r) (barrier_small n hr)

def wallSlope (n : ℕ) (r : ℝ) := (barrier n).H.f r * (n:ℝ)

theorem slope_small (n : ℕ) : Small (wallSlope n) :=
  (test_small _).mul (constant _)

theorem barrier_power (hx : 0 ≤ x) : x^2 * exp (-x)^2 ≤ 2 * exp (-x) := by
  have h : x^2 ≤ 2 * exp x := by
    have hb := Real.pow_div_factorial_le_exp x hx 2
    norm_num at hb
    linarith
  refine (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans_eq ?_
  rw [mul_assoc,sq,←mul_assoc (exp x),←exp_add,add_neg_cancel,exp_zero,one_mul]

theorem slope_bound (n : ℕ) {C : ℝ} (hc : ∀ r ∈ Ioo (0:ℝ) 1, unitWave r ≤ C*(1-r))
    (hr : r ∈ Ioo (0:ℝ) 1) :
    unitWave r^2 * (f.f r^2 * |wallSlope n r|^(2:ℝ)) ≤
      2*(C*f.C)^2 * (barrier n).H.f r := by
  have hb := mul_le_mul (hc _ hr) (f.cap r).2 (f.cap r).1 ((wave_pos hr).le.trans (hc _ hr))
  have hu := pow_le_pow_left₀ (mul_nonneg (wave_pos hr).le (f.cap r).1) hb 2
  have hh := mul_le_mul_of_nonneg_right hu (sq_nonneg (wallSlope n r))
  rw [Real.rpow_two,sq_abs]
  rw [←mul_assoc,←mul_pow]
  refine hh.trans ?_
  rw [wallSlope,barrier_read n hr]
  have hz := barrier_power (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hr.2.le))
  linear_combination (C*f.C)^2 * hz

end UV.MovingChargedDepth.Maximal
