import UV.ConformalGroundDensity
import UV.ManuscriptReviewNovFreeSlope
import UV.HeatLinkSourceIdentification

/-! The tip of the quadrature, its Friedrichs lowest state, and absorption
of the heat-link vacuum at all polynomial orders on the same radial law. -/
noncomputable section
open Filter MeasureTheory Real Set UV.WeightedRadial UV.WeightedRadialSource
open UV.WeightedRadialCurvatureSource (SourceFiniteCurvatureProfile)
open UV.ContinueCollarHSIdentity (radialMeasure)
open UV.ChargedBridge (AngularCharge)
open UV.CollarEigenmode (RealRadialL2)
open UV.HeatLinkGround UV.ExpandedRadialOperator
open scoped Topology
namespace UV.FreeSlopeTip

private theorem clock_quartic {F : ℝ→ℝ} (hf : Continuous F) (fp : ∀ r,0<r → 0<F r)
    {A : ℝ} (hA : 0<A) (upper : ∀ᶠ r in 𝓝[>] (0:ℝ), F r≤A*r^4) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), (16*A*r^3)⁻¹ ≤ profileClock F r := by
  obtain ⟨t,ht,hcap⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp upper
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds
    (show 0<min t 1/2 by exact div_pos (lt_min ht zero_lt_one) zero_lt_two))] with r hr hs
  change 0<r at hr
  change r<min t 1/2 at hs
  have hrt : 2*r≤t := by linarith [min_le_left t 1]
  have hot : 2*r≤1 := by linarith [min_le_right t 1]
  have hr2 : r≤2*r := by linarith
  have low : (∫ _ : ℝ in r..2*r, (16*A*r^4)⁻¹) ≤ ∫ s in r..2*r, (F s)⁻¹ := by
    apply intervalIntegral.integral_mono_on hr2 intervalIntegrable_const
      (profile_inverse_intervalIntegrable_between F hf fp hr (by positivity))
    intro s h
    have sp := hr.trans_le h.1
    apply (inv_le_inv₀ (by positivity) (fp _ sp)).mpr
    have ss := hcap (show s∈Ioc (0:ℝ) t from ⟨sp,h.2.trans hrt⟩)
    change F s≤A*s^4 at ss
    exact ss.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ sp.le h.2 4) hA.le).trans_eq (by ring))
  rw [intervalIntegral.integral_const,smul_eq_mul,←profileClock_sub F hf fp hr (by positivity)] at low
  have eq : (2*r-r)*(16*A*r^4)⁻¹=(16*A*r^3)⁻¹ := by field_simp; norm_num
  linarith only [eq, low, profileClock_nonneg F fp (show 2*r∈Ioc (0:ℝ) 1 from ⟨by positivity,hot⟩)]

variable {f g : ℝ→ℝ} (D : SourceFiniteCurvatureProfile f g)
variable {C : ℝ} (hC : 0<C) (profile_eq : ∀ t>0,f (depth C t)=profile C t)

include hC profile_eq

private theorem metric_quartic :
    ∃ A : ℝ,0<A ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),profileExtension f r≤A*r^4 := by
  let A := sqrt C/56+1
  have lim := proper_radius_quartic_tip hC f profile_eq
  refine ⟨A,by dsimp [A]; positivity,?_⟩
  filter_upwards [lim.eventually_lt_const (show sqrt C/56<A by dsimp [A]; linarith),self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with r h hr hr1
  change 0<r at hr
  rw [profileExtension_eq f ⟨hr.le,le_of_lt hr1⟩]
  exact ((div_lt_iff₀ (pow_pos hr 4)).mp h).le

/-- Exponential suppression in inverse *proper radius cubed* follows from
the selected circumference profile and the actual charged eigen-equation. -/
theorem ground_density (J : AngularCharge) :
    let q := charge J
    let H := radialOperator D q (zero_lt_one.trans_le (charge_ge_one J))
    let G := green D q (zero_lt_one.trans_le (charge_ge_one J))
    ∃ (u : ℝ→ℝ) (w : H.domain) (k B : ℝ), Continuous u ∧
      (∀ r∈Ioo (0:ℝ) 1,0<u r) ∧ (∫ r,u r^2 ∂radialMeasure)=1 ∧
      ‖(w:RealRadialL2)‖=1 ∧ H w=‖G‖⁻¹ • (w:RealRadialL2) ∧
      (∀ᵐ r ∂radialMeasure,(w:RealRadialL2) r=u r) ∧
      (∀ v : H.domain, ‖G‖⁻¹*‖(v:RealRadialL2)‖^2 ≤ inner ℝ (H v) (v:RealRadialL2)) ∧
      0<k ∧ 0<B ∧ ∀ r∈Ioc (0:ℝ) 1,u r^2≤B*exp (-k/r^3) := by
  intro q H G
  let F := profileExtension f
  have fp := extension_positive D
  have hf := extension_continuous D
  have qp := zero_lt_one.trans_le (charge_ge_one J)
  obtain ⟨ψ,η,hψ,zψ,oψ,pψ,nψ,dψ,dη,⟨w,nw,ew,rw⟩,least⟩ := positive_ground_flux
    F hf fp qp (action_positive D).le (extension_action_bound D) (extension_C1_interior D) (extension_clock_tip D)
  let u := fun r => sqrt (F r)*ψ r
  have uc : Continuous u := (continuous_sqrt.comp hf).mul hψ
  obtain ⟨A,hA,cap⟩ := metric_quartic hC profile_eq
  obtain ⟨c,cp,lim⟩ := optical_mode_limit D qp (inv_nonneg.mpr (norm_nonneg _)) hψ zψ pψ dψ dη
  let B := c+1
  have hB : 0<B := by dsimp [B]; linarith only [cp]
  have est : ∀ᶠ r in 𝓝[>] (0:ℝ), ψ r≤B*leftSolution F q r :=
    (lim.eventually_lt_const (show c<B by dsimp [B]; linarith)).mono fun r h =>
      (le_of_lt ((div_lt_iff₀ (exp_pos _)).mp h))
  let k := q/(16*A)
  have kp : 0<k := div_pos qp (by positivity)
  have near : ∀ᶠ r in 𝓝[>] (0:ℝ), u r^2 ≤ action f g*B^2*exp (-k/r^3) := by
    filter_upwards [est,clock_quartic hf fp hA cap,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds zero_lt_one)] with r h1 h2 hr hl
    change 0<r at hr
    have hi : r∈Ioo (0:ℝ) 1 := ⟨hr,hl⟩
    have ex : -q*profileClock F r ≤ -k/r^3 := by
      change (16*A*r^3)⁻¹ ≤ profileClock F r at h2
      have le := mul_le_mul_of_nonneg_left h2 qp.le
      dsimp [k]
      have eq : q*(16*A*r^3)⁻¹ = q/(16*A)/r^3 := by field_simp
      rw [eq] at le
      simpa only [neg_mul,neg_div] using neg_le_neg le
    have e : ψ r≤B*exp (-k/r^3) := h1.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ex) hB.le)
    have e1 : exp (-k/r^3)≤1 := exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr kp.le) (pow_pos hr 3).le)
    have e0 := (exp_pos (-k/r^3)).le
    calc u r^2 = F r*ψ r^2 := by simp only [u,mul_pow,Real.sq_sqrt (show 0≤F r from (fp _ hr).le)]
         _ ≤ action f g*((B*exp (-k/r^3))^2) :=
            mul_le_mul (extension_action_bound D r ⟨hr,le_of_lt hl⟩) (pow_le_pow_left₀ (pψ _ hi).le e 2)
              (sq_nonneg _) (action_positive D).le
         _ = (action f g*B^2)*exp (-k/r^3)^2 := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_of_le_one e0 e1 (by decide : (2:ℕ)≠0)) (mul_nonneg (action_positive D).le (sq_nonneg _))
  obtain ⟨s,hs,hnear⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp near
  obtain ⟨U,hU⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn uc.continuousOn
  let B' := max (action f g*B^2) (U^2*exp (k/s^3))
  refine ⟨u,w,k,B',uc,fun r hr => mul_pos (sqrt_pos.mpr (fp _ hr.1)) (pψ _ hr),?_,nw,ew,rw,least,kp,
    (mul_pos (action_positive D) (sq_pos_of_pos hB)).trans_le (le_max_left ..),?_⟩
  · rw [←nψ]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    simp only [u,mul_pow,Real.sq_sqrt (show 0≤F r from (fp r hr.1).le)]
  · intro r hr
    by_cases small : r≤s
    · exact (hnear ⟨hr.1,small⟩).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (exp_pos _).le)
    · have bd := hU r (show r∈Icc (0:ℝ) 1 from ⟨hr.1.le,hr.2⟩)
      rw [Real.norm_eq_abs] at bd
      have ex : 1≤exp (k/s^3)*exp (-k/r^3) := by
        rw [←exp_add,one_le_exp_iff]
        have hle := div_le_div_of_nonneg_left kp.le (pow_pos hs 3) (pow_le_pow_left₀ hs.le (le_of_not_ge small) 3)
        rw [neg_div]; linarith only [hle]
      calc u r^2 ≤ U^2 := by nlinarith [sq_abs (u r), pow_le_pow_left₀ (abs_nonneg _) bd 2]
           _ ≤ U^2*(exp (k/s^3)*exp (-k/r^3)) := le_mul_of_one_le_right (sq_nonneg _) ex
           _ ≤ _ := by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right ..) (exp_pos _).le

end UV.FreeSlopeTip
