import UV.OpticalVolumeHeatLaw
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-! The Coulomb moment for a marked neutral path with the prepared
Friedrichs radial law. The displacement may depend on the entire path. -/
noncomputable section
namespace UV.SeamResummed
open Set Filter MeasureTheory Real UV.OpticalPairVolume
open scoped Topology

/-- Separation-independent Coulomb majorant along the physical radial history. -/
def coulombClock {T : ℝ} (C : ℝ) (r : RadialHistory T) :=
  ∫ t in (0:ℝ)..T, C*(1+(r.val t)⁻¹)

theorem measurable_coulomb_clock {T : ℝ} (hT : 0 ≤ T) (C : ℝ) :
    Measurable (@coulombClock T C) := by
  let f (p : RadialHistory T × ℝ) := C*(1+(p.1.val p.2)⁻¹)
  have ev : Continuous (fun x : RadialHistory T × ℝ => x.1.val x.2) :=
    continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have mf : Measurable f := measurable_const.mul (measurable_const.add ev.measurable.inv)
  rw [show @coulombClock T C = fun r : RadialHistory T => ∫ t in Ioc (0:ℝ) T, f (r,t) by
    ext; apply intervalIntegral.integral_of_le hT]
  exact (mf.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc 0 T))).measurable

/-- Completing the square against the exact conjugation potential 2/r²
controls arbitrary positive Coulomb couplings on every finite slab. -/
theorem neutral_coulomb_exponential {T : ℝ} (hT : 0 ≤ T)
    (ν : Measure (RadialHistory T)) [IsFiniteMeasure ν] (C b : ℝ) :
    Integrable (fun r => exp (b*coulombClock C r)) (neutralRadialLaw ν) := by
  let L := b*C+(b*C)^2/8
  have base := neutral_hardy_moment (η:=2) hT ν le_rfl
  apply (base.const_mul (exp (T*L))).mono'
    ((measurable_const.mul (measurable_coulomb_clock hT C)).exp.aestronglyMeasurable)
  filter_upwards with r
  rw [Real.norm_of_nonneg (exp_pos _).le, ←exp_add]
  apply exp_le_exp.mpr
  have cp : ContinuousOn (fun t => b*(C*(1+(r.val t)⁻¹))) (Icc 0 T) :=
    continuousOn_const.mul (continuousOn_const.mul (continuousOn_const.add
      (r.val.continuous.continuousOn.inv₀ fun t ht => (r.property t ht).ne')))
  have cj : ContinuousOn (fun t => 2/(r.val t)^2) (Icc 0 T) :=
    continuousOn_const.div (r.val.continuous.pow _).continuousOn fun t ht => (pow_pos (r.property t ht) 2).ne'
  have ci := cj.intervalIntegrable_of_Icc hT (μ:=volume)
  have cl := intervalIntegrable_const (c:=L) (a:=0) (b:=T) (μ:=volume)
  have H := intervalIntegral.integral_mono_on hT (cp.intervalIntegrable_of_Icc hT) (cl.add ci) (fun t _ => by
    rw [div_eq_mul_inv, ←inv_pow]
    dsimp [L]
    nlinarith [sq_nonneg ((r.val t)⁻¹-b*C/4)])
  simpa only [coulombClock,intervalIntegral.integral_const_mul,intervalIntegral.integral_add cl ci,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul] using H

/-- A single moment bound is valid for every hop order and every set of
ordered times having this radial marginal. Its value uses only that marginal
and C, independently of the active/spectator separation. -/
theorem uniform_gauss_moments {T : ℝ} (hT : 0 ≤ T) (ν : Measure (RadialHistory T))
    [IsFiniteMeasure ν] (C : ℝ) (k : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (radial : Ω → RadialHistory T) (mr : Measurable radial)
    (law : μ.map radial = neutralRadialLaw ν) (G : Ω → ℝ) (mg : Measurable G)
    (gn : ∀ᵐ ω ∂μ, 0 ≤ G ω) (dom : ∀ᵐ ω ∂μ, G ω ≤ coulombClock C (radial ω)) :
    Integrable (fun ω => G ω^k) μ ∧
      (∫ ω, G ω^k ∂μ) ≤ (k.factorial:ℝ)*∫ r, exp (coulombClock C r) ∂neutralRadialLaw ν := by
  have me := (measurable_coulomb_clock hT C).exp
  have hi : Integrable (fun r => exp (coulombClock C r)) (μ.map radial) := by
    rw [law]; simpa using neutral_coulomb_exponential hT ν C 1
  have pull := (integrable_map_measure me.aestronglyMeasurable mr.aemeasurable).mp hi
  have bd : ∀ᵐ ω ∂μ, G ω^k ≤ (k.factorial:ℝ)*exp (coulombClock C (radial ω)) := by
    filter_upwards [gn,dom] with ω hn hle
    have one := (div_le_iff₀ (by positivity : (0:ℝ)<k.factorial)).mp (pow_div_factorial_le_exp _ hn k)
    exact one.trans (by rw [mul_comm]; gcongr)
  have intG : Integrable (fun ω => G ω^k) μ := (pull.const_mul (k.factorial:ℝ)).mono'
    ((mg.pow_const k).aestronglyMeasurable) (by
      filter_upwards [gn,bd] with ω hn h
      exact (Real.norm_of_nonneg (pow_nonneg hn k)).symm ▸ h)
  refine ⟨intG, (integral_mono_ae intG (pull.const_mul (k.factorial:ℝ)) bd).trans_eq ?_⟩
  rw [integral_const_mul,←law,integral_map mr.aemeasurable me.aestronglyMeasurable]
  rfl

end UV.SeamResummed
