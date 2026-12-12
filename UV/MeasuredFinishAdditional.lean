import UV.MeasuredFinishHeat
import UV.MeasuredFinishRing
import UV.Frullani

/-! Proper-time identifications and exact depth-averaged covariance. -/
noncomputable section
namespace UV.MeasuredFinish
open MeasureTheory Set Real Filter PhotonRings
open scoped Topology

theorem total_response {a s X : ℝ} {p : ℕ} (ha : 0<a) (hp : 0<p) (hs : 0<s)
    (hX : 0≤X) (e : ℝ) :
    recordResponse s e a p X +
      e^2/(2*π^2) * (∫ x in Ioc (0:ℝ) 1, betaParameter x *
        ∫ t in Ioc 0 a, (1-(t/a)^p)*exp (-(s*t))*(exp (-(betaParameter x*t*X))-1)/t) =
    recordResponse s e a p 0 - e^2/(2*π^2) *
      (∫ x in Ioc (0:ℝ) 1,betaParameter x*log (1+betaParameter x*X/s)) := by
  have hx : -(s/2)<X := by linarith
  rw [←heat_complement ha hp hs e hx,←record_subtraction ha hp hs e hx]
  have eq : response (fun _ => 1) s e X =
      -(e^2/(2*π^2)) * (∫ x in Ioc (0:ℝ) 1,betaParameter x*log (1+betaParameter x*X/s)) := by
    rw [response,integral_prod _ (sub_integrable unit_admissible hs hx),neg_mul,←mul_neg,
      ←integral_neg]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hv
    dsimp only
    rw [←frullani_integral hs (mul_nonneg (beta_bounds hv).1 hX),←integral_const_mul,
      ←integral_neg]
    apply integral_congr_ae
    filter_upwards with t
    simp only [heatSub,frullaniIntegrand,neg_add,add_mul,exp_add]
    ring
  rw [eq]; ring

theorem minimal_response {μ : Measure ℝ} {s X : ℝ} (hμ : ∀ᵐ t ∂μ,0≤t)
    (hs : 0<s) (hX : 0≤X) (e : ℝ) :
    e^2/(2*π^2) * (∫ x in Ioc (0:ℝ) 1,betaParameter x*
      ∫ t, (∫ u in Ioi (0:ℝ),frullaniIntegrand (s+betaParameter x*X) t u) ∂μ) =
    e^2/(2*π^2) * (∫ x in Ioc (0:ℝ) 1,betaParameter x*
      ∫ t,log (1+t/(s+betaParameter x*X)) ∂μ) := by
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  dsimp only
  congr 1
  exact integral_congr_ae (hμ.mono fun _ ht =>
    frullani_integral (add_pos_of_pos_of_nonneg hs (mul_nonneg (beta_bounds hx).1 hX)) ht)

theorem trace_loss (z : ℂ) :
    (∫ u in Ioc (0:ℝ) 1,(1-Complex.exp (-u*z))/u) =
      ∫ u in Ioc (0:ℝ) 1, ∫ t in Ioc (0:ℝ) 1,z*Complex.exp (-u*(t*z)) := by
  apply setIntegral_congr_fun measurableSet_Ioc
  intro u hu
  dsimp only
  have un : (u:ℂ)≠0 := by exact_mod_cast (show u≠0 from hu.1.ne')
  let f := fun t : ℝ => -Complex.exp (-u*(t*z))/u
  have hd (t : ℝ) : HasDerivAt f (z*Complex.exp (-u*(t*z))) t := by
    convert (((hasDerivAt_id' t).ofReal_comp).mul_const z |>.const_mul (-(u:ℂ))
      |>.cexp |>.neg |>.div_const (u:ℂ)) using 1
    field_simp; simp
  have ci : Continuous (fun t : ℝ => z*Complex.exp (-u*(t*z))) := by fun_prop
  rw [←intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (ci.intervalIntegrable _ _)]
  simp [f]; ring

def depthRead (g u r : ℝ) := (r^2/2)/(1+g*(r^2/2)*exp (-(r*u)))

theorem depth_shortfall {g u : ℝ} (hg : 0<g) (hu : 0≤u) :
    let f := ∫ r, depthRead g u r ∂depthLaw
    0<1-f ∧ 1-f≤6*g/(1+u)^5 := by
  intro f
  have mass : (∫ r,r^2/2 ∂depthLaw)=1 := by
    simpa [depthRing,ringValue] using log_depth_ring 1 (le_refl (0:ℝ))
  have im : Integrable (fun r => r^2/2) depthLaw := by
    by_contra bad
    rw [integral_undef bad] at mass; norm_num at mass
  have ir : Integrable (depthRead g u) depthLaw := by
    apply im.mono' (by unfold depthRead; exact (by fun_prop : Measurable _).aestronglyMeasurable)
    filter_upwards with r
    rw [depthRead,norm_eq_abs,abs_of_nonneg (by positivity)]
    exact div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))
  have eq : 1-f=∫ r,r^2/2-depthRead g u r ∂depthLaw := by rw [integral_sub im ir,mass]
  rw [eq]
  constructor
  · have h : ∀ᵐ r ∂depthLaw, 0<r := (withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem measurableSet_Ioi)
    haveI := depth_probability
    apply (integral_pos_iff_support_of_nonneg_ae _ (im.sub ir)).mpr
    · have he : ∀ᵐ r ∂depthLaw,r∈Function.support ((fun r => r^2/2)-depthRead g u) := by
        filter_upwards [h] with r hr
        apply ne_of_gt
        exact sub_pos.mpr (div_lt_self (by positivity) (lt_add_of_pos_right _ (by positivity)))
      by_contra! bad
      have hh := measure_eq_zero_iff_ae_notMem.mp (nonpos_iff_eq_zero.mp bad)
      obtain ⟨r,hr,hrr⟩ := (he.and hh).exists
      exact hrr hr
    · exact ae_of_all _ fun r => sub_nonneg.mpr
        (div_le_self (by positivity) (le_add_of_nonneg_right (by positivity)))
  · have bound : (∫ r, g*(r^2/2*exp (-(r*(u/2))))^2 ∂depthLaw) = 6*g/(1+u)^5 := by
      rw [integral_const_mul,show (∫ r, (r^2/2*exp (-(r*(u/2))))^2 ∂depthLaw) =
        ringValue 2 (u/2) from log_depth_ring 2 (by positivity)]
      norm_num [ringValue,Nat.factorial]; field_simp; ring
    have ib : Integrable (fun r => g*(r^2/2*exp (-(r*(u/2))))^2) depthLaw := by
      by_contra bad
      rw [integral_undef bad] at bound
      exact (show 0<6*g/(1+u)^5 by positivity).ne bound
    rw [←bound]
    apply integral_mono_ae (im.sub ir) ib
    filter_upwards with r
    simp only [Pi.sub_apply,depthRead,mul_pow,←exp_nat_mul]
    norm_num
    rw [show -(2*(r*(u/2))) = -(r*u) by ring]
    field_simp
    nlinarith [show 0≤g^2*r^6*exp (-(r*u))^2 by positivity]

end UV.MeasuredFinish
