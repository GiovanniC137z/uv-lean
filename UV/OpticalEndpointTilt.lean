import UV.OpticalEndpointConjugation

/-! One clipped multiplication followed by one Markov transition. The rate depends on the radial potential alone. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

variable {t K : ℝ} (P : Cost) {N : ℕ}

def node (N : ℕ) (t r : ℝ) := exp (t*clipped P N r)

def tilted (N : ℕ) (ht : 0<t) (F : Test) : Test where
  f r := node P N t r * evolve t F r
  m := ((measurable_const.mul (clip_m P N)).exp).mul (evolve_meas ht F)
  nn r := mul_nonneg (exp_nonneg _) (evolve_pos ..)
  bound := by
    obtain ⟨C,b⟩ := F.bound
    refine ⟨exp (t*N)*C,fun r => ?_⟩
    exact mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_right ..) ht.le))
      (evolve_bound ht F b r) (evolve_pos ..) (exp_nonneg _)

theorem square_int (F : Test) : Integrable (fun r => unitWave r^2 * F.f r^2) radialMeasure := by
  have i := (memLp_two_iff_integrable_sq_norm
    (Lp.stronglyMeasurable (vec F)).aestronglyMeasurable).mp (Lp.memLp _)
  apply i.congr
  filter_upwards [vec_coe F] with r hr
  rw [hr,wave,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow]

theorem compare_step (ht : 0<t) (N : ℕ) (F : Test) :
    ‖vec (tilted P N ht F)‖^2 ≤
      exp (t*energy)^2*(∫ r,squareWeight P t N (vec F) r ∂radialMeasure) := by
  have m : Measurable (squareWeight P t N (vec F)) :=
    (((measurable_const.mul (clip_m P N)).exp).pow_const 2).mul
      ((Lp.stronglyMeasurable _).measurable.norm.pow_const _)
  have i : Integrable (squareWeight P t N (vec F)) radialMeasure := by
    have j := (memLp_two_iff_integrable_sq_norm
      (Lp.stronglyMeasurable (neutralFriedrichsHeat t (vec F))).aestronglyMeasurable).mp (Lp.memLp _)
    apply (j.const_mul (exp (t*N)^2)).mono' m.aestronglyMeasurable
    exact ae_of_all _ fun r => by
      rw [squareWeight,Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exp_nonneg _)
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_right ..) ht.le)) _) (sq_nonneg _)
  rw [vec_sq,wave_integral,←integral_const_mul]
  apply integral_mono_ae (square_int _) (i.const_mul _)
  filter_upwards [heat_conjugate ht F] with r h
  let z := neutralFriedrichsHeat t (vec F) r
  have k : z.re^2≤‖z‖^2 := by
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _
  change unitWave r^2 * (node P N t r * evolve t F r)^2 ≤
    exp (t*energy)^2 * (node P N t r ^ 2 * ‖z‖^2)
  calc
    _ = node P N t r ^ 2 * (unitWave r*evolve t F r)^2 := by ring
    _ = exp (t*energy)^2 * (node P N t r^2 * z.re^2) := by rw [h];dsimp [z];ring
    _ ≤ _ := by gcongr

def rate (K : ℝ) := energy+exp 1*K

theorem tilted_norm (hK : 0≤K) (cut : 4*exp 1*(∫ r,tail P K r ∂radialMeasure) ≤ 1)
    (ht : 0<t) (h : 2*t*N≤1) (F : Test) :
    ‖vec (tilted P N ht F)‖ ≤ exp (t*rate K)*‖vec F‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  apply (compare_step P ht N F).trans
  refine (mul_le_mul_of_nonneg_left (pay_step P hK cut ht h _) (sq_nonneg _)).trans_eq ?_
  rw [rate,mul_add,exp_add,mul_pow,mul_pow,mul_assoc]

end UV.OpticalMoment
