import UV.SelectionFinishGenerator
import UV.ClosedFinishResult

/-! Uniform exponential displacement estimates via a positive heat
supersolution. In the unitary radial coordinate u is the actual
ground half-density. No independent-increment hypothesis is used. -/
noncomputable section
namespace UV.OpticalPairVolume
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ChargedBridge UV.SeamResummed
open UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge UV.OpticalCurrentCone
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal NNReal Topology
private local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure]⟩
private abbrev u := neutralEigenfunction neutralFrequency
private abbrev E := neutralFrequency^2
private abbrev G := complexNeutralGreen
private abbrev P := neutralFriedrichsHeat

open private smooth_neutral_mode from UV.OpticalVolumeHeatLaw
open private on_interval from UV.NeutralTipHeatIncrement
open private cone_iff_radial_ae from UV.NeutralTipHeatKernel
open private dense_lift from UV.SelectionFinishGenerator

private theorem ground_slope {r:ℝ} (hr:r∈Ioo (0:ℝ) 1) :
    r*deriv u r ≤ 2*u r := by
  have cu := smooth_neutral_mode neutralFrequency
  have cv := (contDiff_infty_iff_deriv.mp cu).2
  have du (s) := (cu.differentiable (by simp) s).hasDerivAt
  have dv (s) := (cv.differentiable (by simp) s).hasDerivAt
  let F := fun s:ℝ=>s^2*deriv u s-2*s*u s
  have d (s) (hs:s∈Ioo (0:ℝ) 1) : HasDerivAt F (-(E*s^2*u s)) s := by
    convert (((hasDerivAt_pow 2 s).mul (dv s)).sub
      (((hasDerivAt_id' s).const_mul 2).mul (du s))) using 1
    dsimp only [u,E]
    have hn := hs.1.ne'
    have eq := neutral_first_regular_mode.2.2.2.2 s hs
    field_simp at eq
    norm_num
    linarith only [eq]
  have m : AntitoneOn F (Icc (0:ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc ..)
    · have c : Continuous u := cu.continuous
      have e : Continuous (deriv u) := cv.continuous
      unfold F;fun_prop
    · rw [interior_Icc]
      exact fun s h=>(d s h).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro s hs
    rw [(d s hs).deriv]
    exact neg_nonpos.mpr (mul_nonneg (by unfold E; positivity)
      (neutral_first_regular_mode.2.2.2.1 s hs).le)
  have aux := m (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self hr) hr.1.le
  simp only [F,zero_pow (by decide : (2:ℕ)≠0),zero_mul,mul_zero,sub_zero] at aux
  apply le_of_mul_le_mul_left _ hr.1
  linarith only [aux]

private def barrier (a r:ℝ) := exp (a*r)+exp (-(a*r))
private def slopeA (a r:ℝ) := a*(exp (a*r)-exp (-(a*r)))

private theorem barrier_bound {a:ℝ} (ha:0<a) {r:ℝ} (hr:r∈Ioo (0:ℝ) 1) :
    2*slopeA a r*deriv u r ≤ 8*a^2*barrier a r*u r := by
  have pr := hr.1
  have h : 0≤slopeA a r := mul_nonneg ha.le (sub_nonneg.mpr
    (exp_le_exp.mpr (neg_le_self (by positivity))))
  have small : slopeA a r ≤ 2*a^2*r*barrier a r := by
    have est : 1-2*(a*r)≤exp (-(a*r)-a*r) := by linarith [add_one_le_exp (-(a*r)-a*r)]
    have e := mul_le_mul_of_nonneg_right est (exp_pos (a*r)).le
    rw [←exp_add,sub_add_cancel] at e
    unfold slopeA barrier
    nlinarith only [mul_le_mul_of_nonneg_left e ha.le,
      (by positivity : 0≤a^2*r*exp (-(a*r)))]
  apply le_of_mul_le_mul_left _ pr
  linarith only [mul_le_mul_of_nonneg_left (ground_slope hr) h,
    mul_le_mul_of_nonneg_right small (neutral_first_regular_mode.2.2.2.1 r hr).le]

theorem switched_barrier {a:ℝ} (ha:0<a) :
    ∃ f:RadialL2, f∈closure (range G) ∧ radiallyNonnegative (G f) ∧
      radiallyNonnegative (f+(9*a^2) • G f) ∧
      ∀ᵐ r ∂radialMeasure,(G f) r=(barrier a r*u r:ℝ) := by
  have dp (r:ℝ) : HasDerivAt (barrier a) (slopeA a r) r := by
    have x := (hasDerivAt_id' r).const_mul a
    convert x.exp.add x.neg.exp using 1
    dsimp [barrier,slopeA];ring
  have dq (r:ℝ) : HasDerivAt (slopeA a) (a^2*barrier a r) r := by
    have x := (hasDerivAt_id' r).const_mul a
    convert (x.exp.sub x.neg.exp).const_mul a using 1
    dsimp [barrier,slopeA];ring
  obtain ⟨f,v,e,vv,ff⟩ := neutral_green_ground_multiplier dp dq (by unfold barrier;fun_prop)
  subst v
  refine ⟨f,?_,(cone_iff_radial_ae _).mpr ?_,(cone_iff_radial_ae _).mpr ?_,vv⟩
  · have eq : f=radialComplexLift (radialRealPart f) := by
      apply Lp.ext
      filter_upwards [ff,Complex.ofRealCLM.coeFn_compLpL (radialRealPart f),Complex.reCLM.coeFn_compLpL f]
        with r h a b
      change radialComplexLift (radialRealPart f) r=(((radialRealPart f r):ℝ):ℂ) at a
      change radialRealPart f r=(f r).re at b
      rw [a,b,h,Complex.ofReal_re]
    exact eq.symm ▸ dense_lift _
  · filter_upwards [on_interval,vv] with r hr h
    rw [h,Complex.ofReal_re,Complex.ofReal_im]
    exact ⟨mul_nonneg (by unfold barrier;positivity) (neutral_first_regular_mode.2.2.2.1 r hr).le,rfl⟩
  filter_upwards [on_interval,vv,ff,Lp.coeFn_add f ((9*a^2) • G f),Lp.coeFn_smul (9*a^2) (G f)]
    with r hr g j k l
  simp only [k,Pi.add_apply,l,Pi.smul_apply,G,g,j,Complex.add_re,Complex.add_im,
    Complex.real_smul,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,
    sub_zero,add_zero]
  have p := neutral_first_regular_mode.2.2.2.1 r hr
  have h := barrier_bound ha hr
  unfold u at h
  constructor
  · linarith only [h,mul_nonneg (mul_nonneg (sq_nonneg neutralFrequency) (by unfold barrier;positivity : 0≤barrier a r)) p.le]
  trivial

end UV.OpticalPairVolume
