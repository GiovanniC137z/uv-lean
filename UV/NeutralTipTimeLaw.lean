import UV.NeutralTipPreparedCharge
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Normalized hopping-time measure for a pair of mass m propagated from
its creation at s until detection at T. -/
noncomputable section
namespace UV.SeamResummed
open MeasureTheory Filter Set Real
open scoped ENNReal Topology

def slabWeight (m T s : ℝ) := exp (-(2*m*(T-s)))
def slabMass (m T : ℝ) := (1-exp (-(2*m*T)))/(2*m)
def slabTimeLaw (m T : ℝ) : Measure ℝ :=
  (volume.restrict (Ioc 0 T)).withDensity (fun s => ENNReal.ofReal (slabWeight m T s / slabMass m T))

theorem slab_mass_pos {m T : ℝ} (hm : 0 < m) (hT : 0 < T) : 0 < slabMass m T :=
  div_pos (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity)))) (by positivity)

theorem slab_weight_integral {m T : ℝ} (hm : 0 < m) :
    (∫ s in (0:ℝ)..T, slabWeight m T s) = slabMass m T := by
  have cont : Continuous (slabWeight m T) := by unfold slabWeight; fun_prop
  have deriv (s : ℝ) : HasDerivAt (fun t => slabWeight m T t/(2*m)) (slabWeight m T s) s := by
    have d := (((((hasDerivAt_const s T).sub (hasDerivAt_id s)).const_mul (2*m)).neg).exp).div_const (2*m)
    convert d using 1; simp [slabWeight, hm.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => deriv s) (cont.intervalIntegrable _ _)]
  simp [slabWeight,slabMass,sub_div]

theorem slab_time_probability {m T : ℝ} (hm : 0 < m) (hT : 0 < T) :
    IsProbabilityMeasure (slabTimeLaw m T) := by
  constructor
  have cont : Continuous (slabWeight m T) := by unfold slabWeight; fun_prop
  have intG := cont.continuousOn.integrableOn_Icc (μ:=volume) (a:=(0:ℝ)) (b:=T) |>.mono_set Ioc_subset_Icc_self
  rw [slabTimeLaw, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ←ofReal_integral_eq_lintegral_ofReal (intG.div_const _) (ae_of_all _ (fun s => div_nonneg (exp_pos _).le (slab_mass_pos hm hT).le)),
    integral_div, ←intervalIntegral.integral_of_le hT.le, slab_weight_integral hm,
    div_self (slab_mass_pos hm hT).ne', ENNReal.ofReal_one]

theorem ae_slab_time {m T : ℝ} (_hm : 0 < m) (_hT : 0 < T) :
    ∀ᵐ s ∂slabTimeLaw m T, s ∈ Ioc (0:ℝ) T :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)

/-- A Lebesgue integral over physical insertion times is exactly the
normalized conditional expectation multiplied by the finite-duration mass. -/
theorem slab_time_integral {m T : ℝ} (hm : 0 < m) (hT : 0 < T) (f : ℝ → ℝ) :
    (∫ s in (0:ℝ)..T, slabWeight m T s * f s) =
      slabMass m T * ∫ s, f s ∂slabTimeLaw m T := by
  rw [intervalIntegral.integral_of_le hT.le,slabTimeLaw,
    integral_withDensity_eq_integral_toReal_smul (by unfold slabWeight; fun_prop)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s _
  change slabWeight m T s * f s = slabMass m T * ((ENNReal.ofReal (slabWeight m T s / slabMass m T)).toReal * f s)
  rw [ENNReal.toReal_ofReal (div_nonneg (show 0 ≤ slabWeight m T s from (exp_pos _).le) (slab_mass_pos hm hT).le)]
  field_simp [(slab_mass_pos hm hT).ne']

theorem slab_halfline_mass {m : ℝ} (hm : 0 < m) :
    (∫ τ in Ioi (0:ℝ), exp (-(2*m*τ))) = 1/(2*m) := by
  have H := integral_exp_mul_Ioi (a:= -(2*m)) (neg_lt_zero.mpr (by positivity)) 0
  simpa only [neg_mul,mul_zero,exp_zero,neg_div_neg_eq] using H

/-- The finite-slab time mass approaches the stationary half-line mass. -/
theorem slab_mass_tendsto_halfline {m : ℝ} (hm : 0 < m) :
    Tendsto (slabMass m) atTop (𝓝 (1/(2*m))) := by
  have h := tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (show 0 < 2*m by positivity))
  simpa [slabMass, Function.comp_def] using (tendsto_const_nhds (x:=(1:ℝ))).sub h |>.div_const (2*m)

end UV.SeamResummed
