import UV.OpticalVolumeRadial
import UV.ChargedRadialCore
import Mathlib.MeasureTheory.Measure.Tilted

/-! The neutral radial Friedrichs potential is 2/r² after the unitary
change u=r²ψ. Tilting the free interval path measure by this actual
potential yields its Hardy occupation moment. On a confined path the
potential costs at most 2T/δ² in the exponent. -/

noncomputable section
namespace UV.OpticalPairVolume
open Real Set MeasureTheory Filter
open scoped Topology ContDiff

/-- The unscaled inverse-square clock on a positive continuous path. -/
def inverseSquareClock {T : ℝ} (r : RadialHistory T) :=
  ∫ t in (0:ℝ)..T, ((r.val t)^2)⁻¹

theorem clock_nonneg {T : ℝ} (hT : 0 ≤ T) (r : RadialHistory T) : 0 ≤ inverseSquareClock r :=
  intervalIntegral.integral_nonneg hT fun _ _ => inv_nonneg.mpr (sq_nonneg _)

theorem measurable_clock {T : ℝ} (hT : 0 ≤ T) : Measurable (@inverseSquareClock T) := by
  have ev : Continuous (fun x : RadialHistory T × ℝ => x.1.val x.2) :=
    continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  let f (x : RadialHistory T × ℝ) := ((x.1.val x.2)^2)⁻¹
  have hf : Measurable f := (ev.measurable.pow_const 2).inv
  rw [show @inverseSquareClock T = fun r : RadialHistory T => ∫ t in Ioc (0:ℝ) T, f (r,t) by
    ext; apply intervalIntegral.integral_of_le hT]
  exact (hf.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc 0 T))).measurable

/-- The same coupling constant 2 in the path weight follows from the neutral
unitary conjugation of the original quartic metric on its smooth core. -/
theorem neutral_core_potential (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hs : tsupport ψ ⊆ Ioo 0 1) :
    (∫ r in Ioc (0:ℝ) 1, (deriv (fun x => x^2*ψ x) r)^2 + (2/r^2)*(r^2*ψ r)^2) =
      ∫ r in Ioc (0:ℝ) 1, r^4*(deriv ψ r)^2 := by
  simpa [UV.ChargedBridge.radialForm,UV.CollarEigenmode.potential] using
    UV.ChargedBridge.quartic_metric_core 0 ψ hψ hs

/-- The reference measure already includes preparation of the two endpoints.
The positive tilt includes the complete neutral Schrödinger potential. -/
def neutralRadialLaw {T : ℝ} (ν : Measure (RadialHistory T)) :=
  ν.tilted (fun r => -2*inverseSquareClock r)

private theorem clock_weight_integrable {T : ℝ} (hT : 0 ≤ T)
    (ν : Measure (RadialHistory T)) [IsFiniteMeasure ν] {b : ℝ} (hb : b ≤ 0) :
    Integrable (fun r : RadialHistory T => exp (b*inverseSquareClock r)) ν := by
  apply (integrable_const (1:ℝ)).mono'
    (measurable_const.mul (measurable_clock hT)).exp.aestronglyMeasurable
  filter_upwards with r
  rw [Real.norm_of_nonneg (exp_nonneg _)]
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hb (clock_nonneg hT r))

theorem neutral_law_probability {T : ℝ} (hT : 0 ≤ T) (ν : Measure (RadialHistory T))
    [IsFiniteMeasure ν] [NeZero ν] : IsProbabilityMeasure (neutralRadialLaw ν) :=
  isProbabilityMeasure_tilted (clock_weight_integrable hT ν (b := -2) (by norm_num))

/-- Every inverse-square exponential moment through η=2 is finite. At
η=2 the additional weight exactly cancels the conjugation potential. -/
theorem neutral_hardy_moment {T η : ℝ} (hT : 0 ≤ T) (ν : Measure (RadialHistory T))
    [IsFiniteMeasure ν] (hη : η ≤ 2) :
    Integrable (fun r : RadialHistory T => exp (∫ t in (0:ℝ)..T, η/(r.val t)^2))
      (neutralRadialLaw ν) := by
  rw [neutralRadialLaw,integrable_tilted_iff (clock_weight_integrable hT ν (b := -2) (by norm_num))]
  have h := clock_weight_integrable hT ν (b := η-2) (by linarith)
  apply h.congr
  filter_upwards with r
  rw [show (∫ t in (0:ℝ)..T, η/(r.val t)^2)= η*inverseSquareClock r by
    simp only [div_eq_mul_inv,inverseSquareClock,intervalIntegral.integral_const_mul]]
  rw [smul_eq_mul,←exp_add]
  congr 1
  ring

theorem annular_clock_bound {T δ : ℝ} (hT : 0 ≤ T) (hd : 0 < δ)
    (r : RadialHistory T) (hr : r ∈ annularHistory T δ) :
    inverseSquareClock r ≤ T/δ^2 := by
  have cint : ContinuousOn (fun t => ((r.val t)^2)⁻¹) (Icc 0 T) :=
    (r.val.continuous.pow _).continuousOn.inv₀ fun t ht => (pow_pos (r.property t ht) 2).ne'
  have h := intervalIntegral.integral_mono_on hT (cint.intervalIntegrable_of_Icc hT (μ := volume))
    (intervalIntegrable_const (c := (δ^2)⁻¹)) (fun t ht =>
      inv_anti₀ (sq_pos_of_pos hd) (pow_le_pow_left₀ hd.le (hr t ht).1 2))
  simpa only [inverseSquareClock,intervalIntegral.integral_const, sub_zero,smul_eq_mul,div_eq_mul_inv] using h

/-- The normalized neutral probability of confinement is bounded below by
the prepared free mass times the exact worst potential cost on the annulus. -/
theorem neutral_annulus_mass {T δ : ℝ} (hT : 0 ≤ T) (hd : 0 < δ)
    (ν : Measure (RadialHistory T)) [IsFiniteMeasure ν] [NeZero ν] :
    let Z := ∫ r, exp (-2*inverseSquareClock r) ∂ν
    (exp (-(2*T)/δ^2) / Z)*ν.real (annularHistory T δ) ≤
      (neutralRadialLaw ν).real (annularHistory T δ) := by
  intro Z
  have hint := clock_weight_integrable hT ν (b := -2) (by norm_num)
  have posZ := integral_exp_pos hint
  have hs := (closed_annularHistory T δ).measurableSet
  conv_rhs => rw [measureReal_def,neutralRadialLaw,tilted_apply_eq_ofReal_integral' _ hs,ENNReal.toReal_ofReal
    (setIntegral_nonneg hs (fun r _ => div_nonneg (exp_pos _).le posZ.le))]
  apply setIntegral_ge_of_const_le hs (measure_ne_top ν _) _ (hint.div_const Z).integrableOn
  intro r hr
  apply div_le_div_of_nonneg_right _ posZ.le
  apply exp_le_exp.mpr
  have h := annular_clock_bound hT hd r hr
  linarith only [h,show -(2*T)/δ^2=(-2)*(T/δ^2) by ring]


/-- The sine eigenmode and frequency for the free Dirichlet interval [δ,2δ]. -/
def intervalFrequency (δ : ℝ) (n : ℕ) : ℝ := ((n:ℝ)+1)*π/δ
def intervalMode (δ : ℝ) (n : ℕ) (r : ℝ) : ℝ := sin (intervalFrequency δ n*(r-δ))

private theorem mode_derivative (δ r : ℝ) (n : ℕ) :
    HasDerivAt (intervalMode δ n) (intervalFrequency δ n*cos (intervalFrequency δ n*(r-δ))) r := by
  have h := (((hasDerivAt_id r).sub_const δ).const_mul (intervalFrequency δ n)).sin
  convert h using 1
  dsimp
  ring

/-- These are actual Dirichlet eigenfunctions of the free differential
expression on the confined interval. -/
theorem free_interval_modes {δ : ℝ} (hd : 0 < δ) (n : ℕ) :
    intervalMode δ n δ = 0 ∧ intervalMode δ n (2*δ) = 0 ∧
    ∀ r : ℝ, -deriv (deriv (intervalMode δ n)) r = (intervalFrequency δ n)^2*intervalMode δ n r := by
  refine ⟨by simp [intervalMode],?_,?_⟩
  · have h : intervalFrequency δ n*(2*δ-δ) = ((n:ℝ)+1)*π := by
      dsimp [intervalFrequency]; field_simp; ring
    rw [intervalMode,h]
    simpa using sin_nat_mul_pi (n+1)
  · intro r
    rw [show deriv (intervalMode δ n) = fun x => intervalFrequency δ n*cos (intervalFrequency δ n*(x-δ)) from
      funext fun x => (mode_derivative δ x n).deriv]
    have h := ((((hasDerivAt_id r).sub_const δ).const_mul (intervalFrequency δ n)).cos.const_mul
      (intervalFrequency δ n)).deriv
    simp only [id_eq] at h
    rw [h]
    dsimp [intervalMode]
    ring

private theorem first_mode_integral {δ : ℝ} (hd : 0 < δ) :
    (∫ r in δ..2*δ, intervalMode δ 0 r) = 2*δ/π := by
  let k := intervalFrequency δ 0
  have hk : k = π/δ := by simp [k,intervalFrequency]
  have hkp : 0 < k := hk ▸ div_pos pi_pos hd
  let F := fun r : ℝ => -cos (k*(r-δ))/k
  have derivF (r : ℝ) : HasDerivAt F (intervalMode δ 0 r) r := by
    have h := ((((hasDerivAt_id r).sub_const δ).const_mul k).cos.neg.div_const k)
    convert h using 1
    change sin (k*(r-δ)) = _
    dsimp
    field_simp
  have ct : Continuous (intervalMode δ 0) := by unfold intervalMode; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun r _ => derivF r) (ct.intervalIntegrable ..)]
  dsimp [F]
  rw [show k*(2*δ-δ)=π by rw [hk]; field_simp; ring]
  rw [cos_pi,sub_self,mul_zero,cos_zero,hk]
  field_simp
  ring

/-- Free Dirichlet heat content prepared at both ends by u in L²(dr).
The 2/δ factor is the squared sine-mode normalization. -/
def freeIntervalHeat (T δ : ℝ) (u : ℝ → ℝ) : ℝ := (2/δ)*
  ∑' n : ℕ, exp (-T*(intervalFrequency δ n)^2)*(∫ r in δ..2*δ, u r*intervalMode δ n r)^2

private theorem mode_weights_summable {T δ : ℝ} (hT : 0 < T) (hd : 0 < δ)
    {u : ℝ → ℝ} (hu : Continuous u) :
    Summable fun n : ℕ => exp (-T*(intervalFrequency δ n)^2)*(∫ r in δ..2*δ, u r*intervalMode δ n r)^2 := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := δ) (b := 2*δ)).bddAbove_image (f := fun r : ℝ => |u r|) hu.abs.continuousOn
  have bd (r : ℝ) (hr : r ∈ Icc δ (2*δ)) : |u r| ≤ M := hM (mem_image_of_mem _ hr)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (bd δ ⟨le_rfl,by linarith⟩)
  let a := T*(π/δ)^2
  have ha : 0 < a := mul_pos hT (sq_pos_of_pos (div_pos pi_pos hd))
  have geom := Real.summable_pow_mul_exp_neg_nat_mul 0 ha
  simp only [pow_zero,one_mul] at geom
  apply (geom.mul_right ((M*δ)^2)).of_nonneg_of_le (fun _ => by positivity)
  intro n
  apply mul_le_mul _ _ (sq_nonneg _) (exp_pos _).le
  · apply exp_le_exp.mpr
    dsimp [a,intervalFrequency]
    have H : (n:ℝ) ≤ ((n:ℝ)+1)^2 := by nlinarith [sq_nonneg (n:ℝ)]
    calc
      _ = -(T*(π/δ)^2) * ((n:ℝ)+1)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonpos_left H (neg_nonpos.mpr (by positivity))
  · have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := δ) (b := 2*δ) (C := M)
      (f := fun r => u r*intervalMode δ n r) (fun r hr => by
      rw [uIoc_of_le (by linarith : δ ≤ 2*δ)] at hr
      rw [Real.norm_eq_abs,abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans (bd r ⟨hr.1.le,hr.2⟩))
    rw [Real.norm_eq_abs,show 2*δ-δ=δ by ring,abs_of_pos hd] at h
    exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hM0 hd.le)).mpr h |>.trans_eq' (sq_abs _).symm

/-- A ground preparation satisfying u(r)≥b r² near zero supplies at least
8 b² δ⁵/π² units of first-mode spectral weight on the confined interval.
Higher modes have nonnegative spectral weights. -/
theorem free_interval_heat_lower {T δ b : ℝ} (hT : 0 < T) (hd : 0 < δ) (hb : 0 < b)
    {u : ℝ → ℝ} (hu : Continuous u) (hbelow : ∀ r ∈ Icc δ (2*δ), b*r^2 ≤ u r) :
    (8*b^2/π^2)*δ^5*exp (-(π^2*T)/δ^2) ≤ freeIntervalHeat T δ u := by
  have hd2 : δ ≤ 2*δ := by linarith
  have H : (b*δ^2)*(2*δ/π) ≤ ∫ r in δ..2*δ, u r*intervalMode δ 0 r := by
    rw [←first_mode_integral hd,←intervalIntegral.integral_const_mul]
    have Hc : Continuous (intervalMode δ 0) := by unfold intervalMode; fun_prop
    apply intervalIntegral.integral_mono_on hd2 ((continuous_const.mul Hc).intervalIntegrable _ _)
      ((hu.mul Hc).intervalIntegrable _ _)
    intro r hr
    have hphase : intervalFrequency δ 0*(r-δ) = π*((r-δ)/δ) := by simp [intervalFrequency]; ring
    have hx : (r-δ)/δ ≤ 1 := (div_le_one hd).mpr (by linarith [hr.2])
    have hpos : 0 ≤ intervalMode δ 0 r := by
      rw [intervalMode,hphase]
      apply sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le (div_nonneg (sub_nonneg.mpr hr.1) hd.le))
      exact mul_le_of_le_one_right pi_pos.le hx
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hr.1 2) hb.le).trans (hbelow r hr)) hpos
  have hmode := (mode_weights_summable hT hd hu).sum_le_tsum ({0} : Finset ℕ) (fun n _ => by positivity)
  simp only [Finset.sum_singleton] at hmode
  apply le_trans _ (mul_le_mul_of_nonneg_left hmode (div_nonneg (by norm_num) hd.le))
  have sq := pow_le_pow_left₀ (show 0≤b*δ^2*(2*δ/π) by positivity) H 2
  have eq : -T*(intervalFrequency δ 0)^2 = -(π^2*T)/δ^2 := by simp [intervalFrequency]; ring
  rw [eq]
  calc
    _ = (2/δ)*(exp (-(π^2*T)/δ^2)*(b*δ^2*(2*δ/π))^2) := by field_simp; ring
    _ ≤ _ := by gcongr


/-- Optical volume growth for the neutral inverse-square Feynman–Kac tilt
of a finite prepared free interval path measure. The sole small-interval
identity is the *free* killed heat content for the original endpoints.
Both radial estimates on the interacting tilt are derived. -/
theorem volume_law_of_free_interval {m T κ α v ρ b : ℝ} (hm : 0 < m) (hT : 0 < T)
    (hk : 0 < κ) (ha : 0 < α) (hv : v ≠ 0) (d : ℕ) (hs : (3+(d:ℝ))*α/2 < 2)
    (ν : Measure (RadialHistory T)) [IsFiniteMeasure ν] [NeZero ν]
    (hcap : ∀ᵐ r ∂ν, ∀ t ∈ Icc 0 T, r.val t ≤ 1)
    (hρ : 0 < ρ) (hb : 0 < b) {u : ℝ → ℝ} (hu : Continuous u)
    (hground : ∀ r ∈ Icc 0 (2*ρ), b*r^2 ≤ u r)
    (hfree : ∀ δ : ℝ, 0 < δ → δ ≤ ρ →
      ν.real (annularHistory T δ) = freeIntervalHeat T δ u) :
    let μ := neutralRadialLaw ν
    let F := fun L => pathVacuum m T v κ α L d
    let Z := fun L => ∫ r, F L r ∂μ
    let power := 2/(2-((3+(d:ℝ))*α/2))
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      c*(L^3)^power ≤ log (Z L) ∧ log (Z L) ≤ C*(L^3)^power) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun L => (∫ r in aboveRadius T ε, F L r ∂μ)/Z L) atTop (𝓝 0) := by
  let Z := ∫ r, exp (-2*inverseSquareClock r) ∂ν
  have hpZ : 0 < Z := integral_exp_pos (clock_weight_integrable hT.le ν (b := -2) (by norm_num))
  letI := neutral_law_probability hT.le ν
  apply optical_volume_law (v := v) hm hT hk ha (by norm_num : 0 < (2:ℝ)) hv d hs (neutralRadialLaw ν)
    ((tilted_absolutelyContinuous ν _).ae_le hcap) (neutral_hardy_moment hT.le ν le_rfl)
    (C := (π^2+2)*T) hρ (show 0 < (8*b^2/π^2)/Z by positivity)
  intro δ hd hδ
  have lo := free_interval_heat_lower hT hd hb hu (fun r hr =>
    hground r ⟨hd.le.trans hr.1,hr.2.trans (mul_le_mul_of_nonneg_left hδ (by norm_num))⟩)
  rw [←hfree δ hd hδ] at lo
  have nu := neutral_annulus_mass hT.le hd ν
  apply le_trans _ ((mul_le_mul_of_nonneg_left lo (div_nonneg (exp_pos _).le hpZ.le)).trans nu)
  rw [show -((π^2+2)*T)/δ^2= -(2*T)/δ^2 + -(π^2*T)/δ^2 by ring,exp_add]
  ring_nf
  exact le_rfl


private def besselNumerator (x : ℝ) := sin x - x*cos x

private theorem bessel_derivative (x : ℝ) : HasDerivAt besselNumerator (x*sin x) x := by
  convert (hasDerivAt_sin x).sub ((hasDerivAt_id x).mul (hasDerivAt_cos x)) using 1
  dsimp
  ring

private theorem bessel_root : ∃ k ∈ Ioo π (π+π/2), besselNumerator k = 0 ∧
    ∀ x ∈ Ioo 0 k, 0 < besselNumerator x := by
  have c : Continuous besselNumerator := continuous_sin.sub (continuous_id.mul continuous_cos)
  have atπ : besselNumerator π = π := by simp [besselNumerator]
  have at3 : besselNumerator (π+π/2) = -1 := by simp [besselNumerator, sin_add, cos_add]
  have ends : π ≤ π+π/2 := by linarith [pi_pos]
  obtain ⟨k,hk,hzero⟩ := intermediate_value_Icc' ends c.continuousOn
    (show 0 ∈ Icc (besselNumerator (π+π/2)) (besselNumerator π) by rw [atπ,at3]; exact ⟨by norm_num,pi_pos.le⟩)
  have k1 : π<k := lt_of_le_of_ne hk.1 (fun e => by rw [←e,atπ] at hzero; exact pi_pos.ne' hzero)
  have k2 : k<π+π/2 := lt_of_le_of_ne hk.2 (fun e => by rw [e,at3] at hzero; norm_num at hzero)
  refine ⟨k,⟨k1,k2⟩,hzero,?_⟩
  intro x hx
  by_cases h : x ≤ π
  · have inc : StrictMonoOn besselNumerator (Icc 0 π) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc ..) c.continuousOn
      intro t ht
      rw [interior_Icc] at ht
      rw [(bessel_derivative t).deriv]
      exact mul_pos ht.1 (sin_pos_of_pos_of_lt_pi ht.1 ht.2)
    simpa [besselNumerator] using inc (left_mem_Icc.mpr pi_pos.le) ⟨hx.1.le,h⟩ hx.1
  · have dec : StrictAntiOn besselNumerator (Icc π (π+π/2)) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc ..) c.continuousOn
      intro t ht
      rw [interior_Icc] at ht
      rw [(bessel_derivative t).deriv]
      apply mul_neg_of_pos_of_neg (pi_pos.trans ht.1)
      have hp := sin_pos_of_pos_of_lt_pi (sub_pos.mpr ht.1) (show t-π<π by linarith [ht.2,pi_pos])
      simpa [sin_sub] using hp
    simpa [hzero] using dec ⟨(lt_of_not_ge h).le,(hx.2.trans k2).le⟩ hk hx.2

/-- The regular neutral solution in the unitary radial coordinate. It is
continuous at the Friedrichs tip, including its removable sine quotient. -/
def neutralEigenfunction (k r : ℝ) := sinc (k*r)-cos (k*r)

theorem continuous_neutral_eigenfunction (k : ℝ) : Continuous (neutralEigenfunction k) :=
  (continuous_sinc.comp (continuous_const.mul continuous_id)).sub (continuous_cos.comp (continuous_const.mul continuous_id))

private theorem neutral_eq {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    neutralEigenfunction k r = besselNumerator (k*r)/(k*r) := by
  rw [neutralEigenfunction,sinc_of_ne_zero (mul_pos hk hr).ne',besselNumerator]
  field_simp

/-- A quantitative tip bound for the analytic regular solution, valid up
to the explicit half-wave scale π/(2k). -/
theorem neutral_ground_tip {k r : ℝ} (hk : 0 < k) (hr : 0 ≤ r) (hkr : k*r ≤ π/2) :
    (2*k^2/(3*π))*r^2 ≤ neutralEigenfunction k r := by
  rcases hr.eq_or_lt with e|hr
  · simp [←e,neutralEigenfunction]
  let x := k*r
  have hx : 0 < x := mul_pos hk hr
  rw [neutral_eq hk hr]
  apply (le_div_iff₀ hx).mpr
  have hprim := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := x)
    (fun t _ => bessel_derivative t) ((continuous_id.mul continuous_sin).intervalIntegrable _ _)
  rw [show besselNumerator 0=0 by simp [besselNumerator],sub_zero] at hprim
  have h := intervalIntegral.integral_mono_on hx.le
    (((continuous_const (y := 2/π)).mul (continuous_id.pow 2)).intervalIntegrable 0 x (μ := volume))
    ((continuous_id.mul continuous_sin).intervalIntegrable _ _) (fun t ht => by
      have it := mul_le_sin ht.1 (ht.2.trans hkr)
      calc 2/π*t^2 = t*((2/π)*t) := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_left it ht.1)
  simp only [id_eq] at h
  rw [hprim,intervalIntegral.integral_const_mul,integral_pow] at h
  norm_num at h
  apply le_trans (le_of_eq ?_) h
  dsimp [x]
  ring

private def regularSlope (k r : ℝ) :=
  cos (k*r)/r - sin (k*r)/(k*r^2) + k*sin (k*r)

private theorem regular_eigen_derivative {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    HasDerivAt (neutralEigenfunction k) (regularSlope k r) r := by
  have d := (hasDerivAt_id r).const_mul k
  have h := (d.sin.div d (mul_pos hk hr).ne').sub d.cos
  apply (h.congr_of_eventuallyEq (f₁ := neutralEigenfunction k) ?_).congr_deriv
  · dsimp [regularSlope]; field_simp; ring
  · filter_upwards [Ioi_mem_nhds hr] with t ht
    simp [neutralEigenfunction,sinc_of_ne_zero (mul_pos hk ht).ne']

private theorem regular_slope_derivative {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    HasDerivAt (regularSlope k) ((2/r^2-k^2)*neutralEigenfunction k r) r := by
  have d := (hasDerivAt_id r).const_mul k
  have h := (d.cos.div (hasDerivAt_id r) hr.ne').sub
    (d.sin.div (((hasDerivAt_id r).pow 2).const_mul k) (mul_pos hk (pow_pos hr _)).ne')
  convert h.add (d.sin.const_mul k) using 1
  rw [neutralEigenfunction,sinc_of_ne_zero (mul_pos hk hr).ne']
  dsimp
  field_simp [hk.ne',hr.ne']
  ring

/-- The first positive zero of sin k−k cos k. -/
def neutralFrequency : ℝ := Classical.choose bessel_root

/-- The selected positive solution solves the neutral singular
Schrödinger equation at every interior radius and vanishes at the two
Dirichlet ends in the unitary radial coordinate. -/
theorem neutral_first_regular_mode :
    let k := neutralFrequency
    k ∈ Ioo π (π+π/2) ∧ neutralEigenfunction k 0=0 ∧ neutralEigenfunction k 1=0 ∧
      (∀ r ∈ Ioo 0 1, 0 < neutralEigenfunction k r) ∧
      ∀ r ∈ Ioo 0 1, -deriv (deriv (neutralEigenfunction k)) r +
        (2/r^2)*neutralEigenfunction k r=k^2*neutralEigenfunction k r := by
  intro k
  obtain ⟨hk,hzero,hfirst⟩ := Classical.choose_spec bessel_root
  change k ∈ Ioo π (π+π/2) at hk
  change besselNumerator k = 0 at hzero
  change ∀ x ∈ Ioo 0 k, 0 < besselNumerator x at hfirst
  have kp := pi_pos.trans hk.1
  refine ⟨hk,by simp [neutralEigenfunction],?_,?_,?_⟩
  · rw [neutral_eq kp zero_lt_one,mul_one,hzero,zero_div]
  · intro r hr
    rw [neutral_eq kp hr.1]
    exact div_pos (hfirst (k*r) ⟨mul_pos kp hr.1,mul_lt_of_lt_one_right kp hr.2⟩) (mul_pos kp hr.1)
  intro r hr
  have er : deriv (neutralEigenfunction k) =ᶠ[𝓝 r] regularSlope k := by
    filter_upwards [Ioi_mem_nhds hr.1] with t ht
    exact (regular_eigen_derivative kp ht).deriv
  rw [er.deriv_eq,(regular_slope_derivative kp hr.1).deriv]
  ring

/-- The free interval survival identity for the explicit neutral regular
endpoints suffices. No small-annulus lower bound or Hardy path moment is
assumed on either measure. -/
theorem volume_law_neutral_preparation {m T κ α v : ℝ} (hm : 0 < m) (hT : 0 < T)
    (hk : 0 < κ) (ha : 0 < α) (hv : v ≠ 0) (d : ℕ) (hs : (3+(d:ℝ))*α/2 < 2)
    (ν : Measure (RadialHistory T)) [IsFiniteMeasure ν] [NeZero ν]
    (hcap : ∀ᵐ r ∂ν, ∀ t ∈ Icc 0 T, r.val t ≤ 1)
    (hfree : ∀ δ : ℝ, 0 < δ → δ ≤ π/(4*neutralFrequency) →
      ν.real (annularHistory T δ) = freeIntervalHeat T δ (neutralEigenfunction neutralFrequency)) :
    let μ := neutralRadialLaw ν
    let F := fun L => pathVacuum m T v κ α L d
    let Z := fun L => ∫ r, F L r ∂μ
    let power := 2/(2-((3+(d:ℝ))*α/2))
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      c*(L^3)^power ≤ log (Z L) ∧ log (Z L) ≤ C*(L^3)^power) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun L => (∫ r in aboveRadius T ε, F L r ∂μ)/Z L) atTop (𝓝 0) := by
  have kp : 0 < neutralFrequency := pi_pos.trans neutral_first_regular_mode.1.1
  apply volume_law_of_free_interval hm hT hk ha hv d hs ν hcap
    (div_pos pi_pos (by positivity : 0 < 4*neutralFrequency))
    (show 0 < 2*neutralFrequency^2/(3*π) by positivity)
    (continuous_neutral_eigenfunction _) _ hfree
  intro r hr
  apply neutral_ground_tip kp hr.1
  calc
    _ ≤ neutralFrequency*(2*(π/(4*neutralFrequency))) := mul_le_mul_of_nonneg_left hr.2 kp.le
    _ = π/2 := by field_simp; ring


/-- On every interior Dirichlet core interval the nonnegative transformed
form bounds the Rayleigh quotient below by the energy of the selected
positive solution. All compactly supported smooth tests admit such an
interval around their support. -/
theorem neutral_ground_form_lower {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (f df : ℝ → ℝ) (hc : Continuous f) (hd : Continuous df)
    (hdiff : ∀ r ∈ Icc a b, HasDerivAt f (df r) r) (fa : f a=0) (fb : f b=0) :
    neutralFrequency^2*(∫ r in a..b, (f r)^2) ≤
      ∫ r in a..b, (df r)^2+(2/r^2)*(f r)^2 := by
  let k := neutralFrequency
  let U := neutralEigenfunction k
  let w (r : ℝ) := regularSlope k r/U r
  let v (r : ℝ) := (2/r^2-k^2-(w r)^2)*(f r)^2 + w r*2*f r*df r
  obtain ⟨hk,_,_,positive,_⟩ := neutral_first_regular_mode
  have kp : 0 < k := pi_pos.trans hk.1
  have hr (r : ℝ) (h : r ∈ Icc a b) : r ∈ Ioo 0 1 := ⟨ha.trans_le h.1,h.2.trans_lt hb⟩
  have dw (r : ℝ) (h : r ∈ Icc a b) : HasDerivAt w (2/r^2-k^2-(w r)^2) r := by
    have ur := (positive r (hr r h)).ne'
    have calcD := (regular_slope_derivative kp (hr r h).1).div
      (regular_eigen_derivative kp (hr r h).1) ur
    convert calcD using 1
    dsimp [w,U,k]
    field_simp [ur]
  have cw : ContinuousOn w (Icc a b) := fun r h => (dw r h).continuousAt.continuousWithinAt
  have cV : ContinuousOn (fun r : ℝ => 2/r^2) (Icc a b) :=
    continuousOn_const.div (continuous_id.pow _).continuousOn fun r h => (pow_pos (hr r h).1 _).ne'
  have cv : ContinuousOn v (Icc a b) :=
    (((cV.sub continuousOn_const).sub (cw.pow 2)).mul (hc.pow 2).continuousOn).add
      (((cw.mul continuousOn_const).mul hc.continuousOn).mul hd.continuousOn)
  have dv (r : ℝ) (h : r ∈ uIcc a b) : HasDerivAt (fun r => w r*(f r)^2) (v r) r := by
    rw [uIcc_of_le hab] at h
    convert (dw r h).mul ((hdiff r h).pow 2) using 1
    dsimp [v]
    ring
  have zero := intervalIntegral.integral_eq_sub_of_hasDerivAt dv (cv.intervalIntegrable_of_Icc hab (μ := volume))
  simp [fa,fb] at zero
  let F (r : ℝ) := (df r)^2+(2/r^2)*(f r)^2
  have cint : IntervalIntegrable F volume a b :=
    ((hd.pow 2).continuousOn.add (cV.mul (hc.pow 2).continuousOn)).intervalIntegrable_of_Icc hab
  have pos : 0 ≤ ∫ r in a..b, (F r-v r)-k^2*(f r)^2 := by
    apply intervalIntegral.integral_nonneg hab
    intro r _
    dsimp [F,v]
    nlinarith only [sq_nonneg (df r-w r*f r)]
  rw [intervalIntegral.integral_sub (cint.sub (cv.intervalIntegrable_of_Icc hab))
      (((hc.pow 2).intervalIntegrable a b).const_mul _),
    intervalIntegral.integral_sub cint (cv.intervalIntegrable_of_Icc hab),
    intervalIntegral.integral_const_mul,zero,sub_zero] at pos
  exact sub_nonneg.mp pos


private theorem smooth_sinc : ContDiff ℝ ∞ sinc := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    obtain ⟨p,hp⟩ := (analyticAt_sin : AnalyticAt ℝ sin 0)
    rw [sinc_eq_dslope]
    exact hp.has_fpower_series_dslope_fslope.analyticAt.contDiffAt
  · apply (contDiff_sin.contDiffAt.div contDiffAt_id hx).congr_of_eventuallyEq
    filter_upwards [isOpen_ne.mem_nhds hx] with t ht
    exact sinc_of_ne_zero ht

private theorem smooth_neutral_mode (k : ℝ) : ContDiff ℝ ∞ (neutralEigenfunction k) :=
  (smooth_sinc.comp (contDiff_const.mul contDiff_id)).sub (contDiff_cos.comp (contDiff_const.mul contDiff_id))

/-- The positive regular Dirichlet solution attains its energy in the
original inverse-square form, including the tip. Both norms are finite,
and the squared L² norm is strictly positive. -/
theorem neutral_eigenmode_energy :
    let k := neutralFrequency
    let u := neutralEigenfunction k
    let F := fun r : ℝ => (deriv u r)^2+(2/r^2)*(u r)^2
    IntervalIntegrable F volume 0 1 ∧ 0 < ∫ r in (0:ℝ)..1, (u r)^2 ∧
    (∫ r in (0:ℝ)..1, F r)=k^2*(∫ r in (0:ℝ)..1, (u r)^2) := by
  intro k u F
  obtain ⟨_,u0,u1,pos,ode⟩ := neutral_first_regular_mode
  have c : ContDiff ℝ ∞ u := smooth_neutral_mode k
  have der := (contDiff_infty_iff_deriv.mp c).2
  have der₂ := (contDiff_infty_iff_deriv.mp der).2
  let J (r : ℝ) := (deriv u r)^2+u r*deriv (deriv u) r
  have cJ : Continuous J := (der.continuous.pow 2).add (c.continuous.mul der₂.continuous)
  have eqF (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : F r = k^2*(u r)^2 + J r := by
    rcases hr.1.eq_or_lt with e|h
    · rw [←e]; dsimp [F,J]; change u 0=0 at u0; rw [u0]; ring
    rcases hr.2.eq_or_lt with e|h'
    · rw [e]; dsimp [F,J]; change u 1=0 at u1; rw [u1]; ring
    have H := congrArg (· * u r) (ode r ⟨h,h'⟩)
    change (-deriv (deriv u) r+2/r^2*u r)*(u r) = k^2*u r*(u r) at H
    dsimp [F,J]
    linarith only [H]
  have cF : ContinuousOn F (Icc 0 1) :=
    ((continuous_const.mul (c.continuous.pow 2)).add cJ).continuousOn.congr eqF
  refine ⟨cF.intervalIntegrable_of_Icc zero_le_one,?_,?_⟩
  · apply intervalIntegral.integral_pos zero_lt_one (c.continuous.pow 2).continuousOn (fun _ _ => sq_nonneg _)
    exact ⟨1/2,by constructor <;> norm_num,sq_pos_of_pos (pos (1/2) (by constructor <;> norm_num))⟩
  have hD (r : ℝ) : HasDerivAt (fun r => u r*deriv u r) (J r) r := by
    convert ((c.differentiable (by simp) r).hasDerivAt).mul ((der.differentiable (by simp) r).hasDerivAt) using 1
    dsimp [J]
    ring
  have net := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (fun r _ => hD r) (cJ.intervalIntegrable ..)
  change u 0=0 at u0
  change u 1=0 at u1
  simp [u0,u1] at net
  rw [intervalIntegral.integral_congr (fun r hr => eqF r (by simpa [uIcc_of_le zero_le_one] using hr)),
    intervalIntegral.integral_add (((c.continuous.pow 2).intervalIntegrable _ _).const_mul _) (cJ.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,net,add_zero]

end UV.OpticalPairVolume
