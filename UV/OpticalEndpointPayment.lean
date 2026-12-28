import UV.OpticalEndpointTail

/-! The clipped left-endpoint tilt has an operator norm bound uniform in the clipping level once the time step is fine enough. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

variable {t K : ℝ} (P : Cost) {N : ℕ}
def squareWeight (t : ℝ) (N : ℕ) (f : RadialL2) (r : ℝ) :=
  exp (t*clipped P N r)^2 * ‖neutralFriedrichsHeat t f r‖^2

theorem step_dom (ht : 0<t) (h : 2*t*N≤1) (f : RadialL2) :
    ∀ᵐ r ∂radialMeasure,squareWeight P t N f r ≤
      (1+2*t*exp 1*K)*‖neutralFriedrichsHeat t f r‖^2 +
      8*t*exp 1*‖energyVec t f‖^2 * tail P K r := by
  filter_upwards [step_tip t f,radial_in] with r hr p
  let a := max (P.V r-K) 0
  have b : 0≤a := le_max_right _ _
  have c : clipped P N r ≤ K+a := (min_le_left _ _).trans (by
    have hq : P.V r-K≤a := le_max_left _ _
    linarith only [hq])
  let z := ‖neutralFriedrichsHeat t f r‖^2
  have z0 : 0≤z := sq_nonneg _
  have u : z ≤ 4*r*‖energyVec t f‖^2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hr 2).trans_eq ?_
    rw [mul_pow,mul_pow,sq_sqrt p.1.le]
    ring
  have v := exp_step ht (clip_nn P N r)
    ((mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans h)
  calc
    _ ≤ (1+2*t*exp 1*(K+a))*z := mul_le_mul_of_nonneg_right (v.trans
      (by nlinarith only [mul_le_mul_of_nonneg_left c (show 0≤2*t*exp 1 by positivity)])) z0
    _ = (1+2*t*exp 1*K)*z+2*t*exp 1*a*z := by ring
    _ ≤ _ := add_le_add le_rfl ((mul_le_mul_of_nonneg_left u
      (show 0≤2*t*exp 1*a by positivity)).trans_eq (by dsimp [tail,a];ring))

theorem half_norm (f : RadialL2) :
    (∫ r,‖f r‖^2 ∂radialMeasure)=‖f‖^2 := by
  have hi := L2.integrable_inner (𝕜:=ℂ) f f
  have e := congrArg RCLike.re (L2.inner_def (𝕜:=ℂ) f f)
  rw [←integral_re hi] at e
  simpa only [←norm_sq_eq_re_inner] using e.symm

theorem pay_step (hK : 0≤K) (cut : 4*exp 1*(∫ r,tail P K r ∂radialMeasure) ≤ 1)
    (ht : 0<t) (h : 2*t*N≤1) (f : RadialL2) :
    (∫ r,squareWeight P t N f r ∂radialMeasure) ≤ exp (t*(exp 1*K))^2*‖f‖^2 := by
  have i := (memLp_two_iff_integrable_sq_norm
    (Lp.stronglyMeasurable (neutralFriedrichsHeat t f)).aestronglyMeasurable).mp (Lp.memLp _)
  let A := 1+2*t*exp 1*K
  let B := 8*t*exp 1*‖energyVec t f‖^2
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    ((i.const_mul A).add ((tail_int P hK).const_mul B)) (step_dom P ht h f)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (i.const_mul A) ((tail_int P hK).const_mul B),
    integral_const_mul,integral_const_mul,half_norm]
  have a : 1≤A := le_add_of_nonneg_right (by positivity)
  have b : A≤exp (t*(exp 1*K))^2 := by
    rw [sq,←exp_add]
    apply le_trans _ (Real.add_one_le_exp _)
    exact le_of_eq (by unfold A;ring)
  have c : B*(∫ r,tail P K r ∂radialMeasure) ≤ A*(2*t*‖energyVec t f‖^2) := by
    have p := mul_le_mul_of_nonneg_right (cut.trans a)
      (show 0≤2*t*‖energyVec t f‖^2 by positivity)
    dsimp only [B]
    linarith only [p]
  exact (add_le_add le_rfl c).trans ((le_of_eq (mul_add ..).symm).trans
    (mul_le_mul b (energy_law ht f) (by positivity) (by positivity)))

end UV.OpticalMoment
