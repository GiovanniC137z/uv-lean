import UV.AdvanceCollarResonanceBump
import UV.RadialSingletJensen

/-! Smooth localized radial tests for the annular lower bound on the
248-dimensional ball. All integrals use the radial probability density
248 r^247 on the unit interval. -/

noncomputable section
open Set MeasureTheory Real UV.AdvanceCollarResonanceBump
open scoped ContDiff
namespace UV.RadialSinglet

private def mass (u : ℝ → ℝ) : ℝ := ∫ r : ℝ, 248*r^247*(u r)^2

def ballMass (u : ℝ → ℝ) : ℝ := ∫ r in Ioc (0:ℝ) 1, 248*r^247*(u r)^2

def annularDilation (R : ℝ) (u : ℝ → ℝ) (r : ℝ) : ℝ := (R^124)⁻¹*u (r/R)

private theorem mass_scalar (a : ℝ) (u : ℝ → ℝ) :
    mass (fun r => a*u r) = a^2 * mass u := by
  unfold mass
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with r
  ring

private theorem mass_dilate {R : ℝ} (hR : 0 < R) (u : ℝ → ℝ) :
    mass (annularDilation R u) = mass u := by
  have e (r : ℝ) : 248*r^247*(annularDilation R u r)^2 =
      R⁻¹*(248*(r/R)^247*(u (r/R))^2) := by
    unfold annularDilation
    field_simp
  unfold mass
  simp_rw [e,integral_const_mul]
  rw [Measure.integral_comp_div (fun s => 248*s^247*(u s)^2),abs_of_pos hR,smul_eq_mul,
    inv_mul_cancel_left₀ hR.ne']

private theorem dilate_deriv {u : ℝ → ℝ} (hu : Differentiable ℝ u) (R r : ℝ) :
    deriv (annularDilation R u) r = R⁻¹ * annularDilation R (deriv u) r := by
  have h := (((hu (r/R)).hasDerivAt).comp r ((hasDerivAt_id r).div_const R)).const_mul ((R^124)⁻¹)
  convert h.deriv using 1
  unfold annularDilation
  simp only [one_div]
  ring

private theorem dilate_zero {R : ℝ} (hR : 0 < R) {u : ℝ → ℝ}
    (hu : ∀ r ∉ Ioo (1:ℝ) 2, u r = 0) (r : ℝ) (hr : r ∉ Ioo R (2*R)) :
    annularDilation R u r = 0 := by
  have h : r/R ∉ Ioo (1:ℝ) 2 := fun hh => hr ⟨by linarith [(lt_div_iff₀ hR).mp hh.1],
    (div_lt_iff₀ hR).mp hh.2⟩
  simp [annularDilation,hu _ h]

private theorem ballMass_eq {R : ℝ} (hR : 0 < R) (hcap : 2*R ≤ 1)
    {u : ℝ → ℝ} (hu : ∀ r ∉ Icc R (2*R), u r = 0) : ballMass u = mass u := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro r hr
  have h : r ∉ Icc R (2*R) := fun hh => hr ⟨hR.trans_le hh.1,hh.2.trans hcap⟩
  simp [hu r h]

private theorem annulus_mass_pos {u : ℝ → ℝ} (hc : Continuous u)
    (hs : ∀ r ∉ Ioo (1:ℝ) 2, u r = 0) (hx : ∃ x, u x ≠ 0) : 0 < mass u := by
  let f := fun r : ℝ => 248*r^247*(u r)^2
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hzero (r : ℝ) (hr : r ∉ Ioo (1:ℝ) 2) : f r = 0 := by simp [f,hs _ hr]
  have hcompact : HasCompactSupport f := HasCompactSupport.intro isCompact_Icc
    fun r hr => hzero r (fun hh => hr (Ioo_subset_Icc_self hh))
  obtain ⟨x,hx⟩ := hx
  have hxin : x ∈ Ioo (1:ℝ) 2 := by by_contra hn; exact hx (hs _ hn)
  have hxp : 0 < x := zero_lt_one.trans hxin.1
  apply integral_pos_of_integrable_nonneg_nonzero (x := x) hf (hf.integrable_of_hasCompactSupport hcompact)
  · intro r
    by_cases hr : r ∈ Ioo (1:ℝ) 2
    · have hp : 0 < r := zero_lt_one.trans hr.1
      dsimp [f]; positivity
    · exact (hzero _ hr).ge
  · dsimp [f]; positivity

private def normalize (u : ℝ → ℝ) (r : ℝ) := (sqrt (mass u))⁻¹*u r

private theorem normalized_mass {u : ℝ → ℝ} (hu : 0 < mass u) : mass (normalize u) = 1 := by
  change mass (fun r => (sqrt (mass u))⁻¹*u r) = 1
  rw [mass_scalar,inv_pow,sq_sqrt hu.le,inv_mul_cancel₀ hu.ne']

/-- One pair of smooth profiles works for every sufficiently small annulus.
Both dilates are unit vectors in the radial law. Multiplication by r⁻²
and the kinetic energy of the normalized result have the exact scale. -/
theorem smooth_annular_unit_tests :
    ∃ (h g : ℝ → ℝ) (a K : ℝ), ContDiff ℝ ∞ h ∧ ContDiff ℝ ∞ g ∧ 0 < a ∧ 0 ≤ K ∧
      ∀ R : ℝ, 0 < R → 2*R ≤ 1 →
        (∀ r ∉ Ioo R (2*R), annularDilation R h r = 0 ∧ annularDilation R g r = 0) ∧
        ballMass (annularDilation R h) = 1 ∧ ballMass (annularDilation R g) = 1 ∧
        (∀ r, (r^2)⁻¹ * annularDilation R h r = (a/R^2)*annularDilation R g r) ∧
        ballMass (deriv (annularDilation R g)) = K/R^2 := by
  let u := resonanceBump 1
  have us := resonance_bump_smooth 1
  have uz (r : ℝ) (hr : r ∉ Ioo (1:ℝ) 2) : u r = 0 :=
    resonance_bump_zero_off_support zero_lt_one (by simpa using hr)
  have ux : ∃ r, u r ≠ 0 := by
    by_contra! hz
    have h := resonance_bump_norm (h := 1) zero_lt_one
    change (∫ r in Icc 1 (2*1), u r ^ 2) = 1 at h
    simp [hz] at h
  let v := fun r : ℝ => r^2 * u r
  have vs : ContDiff ℝ ∞ v := (contDiff_id.pow 2).mul us
  have vz (r : ℝ) (hr : r ∉ Ioo (1:ℝ) 2) : v r = 0 := by simp [v,uz _ hr]
  have vx : ∃ r, v r ≠ 0 := by
    obtain ⟨x,hx⟩ := ux
    have hh : x ∈ Ioo (1:ℝ) 2 := by by_contra hn; exact hx (uz _ hn)
    exact ⟨x,mul_ne_zero (pow_ne_zero _ (zero_lt_one.trans hh.1).ne') hx⟩
  have mu := annulus_mass_pos us.continuous uz ux
  change 0 < mass u at mu
  have mv := annulus_mass_pos vs.continuous vz vx
  let g := normalize u
  let h := normalize v
  have gs : ContDiff ℝ ∞ g := contDiff_const.mul us
  have hs : ContDiff ℝ ∞ h := contDiff_const.mul vs
  have gz (r : ℝ) (hr : r ∉ Ioo (1:ℝ) 2) : g r = 0 := by simp [g,normalize,uz _ hr]
  have hz (r : ℝ) (hr : r ∉ Ioo (1:ℝ) 2) : h r = 0 := by simp [h,normalize,vz _ hr]
  let K := mass (deriv g)
  have dg (r : ℝ) (hr : r ∉ Icc (1:ℝ) 2) : deriv g r = 0 := by
    apply Function.notMem_support.mp
    intro hh
    have subset : tsupport g ⊆ Icc (1:ℝ) 2 := closure_minimal
      (fun x hx => by by_contra hn; exact hx (gz x (fun he => hn (Ioo_subset_Icc_self he)))) isClosed_Icc
    exact hr (subset (support_deriv_subset hh))
  have hK : 0 ≤ K := by
    apply integral_nonneg
    intro r
    by_cases hmem : r ∈ Icc (1:ℝ) 2
    · have hp := zero_lt_one.trans_le hmem.1
      positivity
    · simp [dg _ hmem]
  refine ⟨h,g,sqrt (mass u)/sqrt (mass v),K,hs,gs,div_pos (sqrt_pos.2 mu) (sqrt_pos.2 mv),hK,?_⟩
  intro R hR hcap
  have out (f : ℝ → ℝ) (hf : ∀ r ∉ Ioo (1:ℝ) 2, f r = 0) := dilate_zero hR hf
  have restricted (f : ℝ → ℝ) (hf : ∀ r ∉ Ioo (1:ℝ) 2, f r = 0) :
      ballMass (annularDilation R f) = mass f :=
    (ballMass_eq hR hcap fun r hr => out f hf r (fun hm => hr (Ioo_subset_Icc_self hm))).trans
      (mass_dilate hR f)
  refine ⟨fun r hr => ⟨out h hz r hr,out g gz r hr⟩,
    (restricted h hz).trans (normalized_mass mv),(restricted g gz).trans (normalized_mass mu),?_,?_⟩
  · intro r
    by_cases hr : r = 0
    · subst r
      simp [out g gz 0 (fun hh => (not_lt_of_ge hR.le) hh.1)]
    · dsimp [annularDilation,h,g,normalize,v]
      change 0 < mass (fun r => r^2 * u r) at mv
      field_simp [hr,hR.ne',(sqrt_pos.2 mu).ne',(sqrt_pos.2 mv).ne']
  · have der := dilate_deriv (gs.differentiable (by simp)) R
    have outside (r : ℝ) (hr : r ∉ Icc R (2*R)) : deriv (annularDilation R g) r = 0 := by
      have hx : r/R ∉ Icc (1:ℝ) 2 := fun hh => hr ⟨by linarith [(le_div_iff₀ hR).mp hh.1],
        (div_le_iff₀ hR).mp hh.2⟩
      simp [der,annularDilation,dg _ hx]
    rw [ballMass_eq hR hcap outside,show deriv (annularDilation R g) =
        (fun r => R⁻¹ * annularDilation R (deriv g) r) from funext der,mass_scalar,mass_dilate hR]
    dsimp [K]
    ring

end UV.RadialSinglet
