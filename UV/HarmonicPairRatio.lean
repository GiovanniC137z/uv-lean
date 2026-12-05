import UV.HarmonicPhotonCut

/-! The harmonic two-current comparison on the timelike ray. Scaling
by the physical squared mass is a change of the mass integration variable. -/
noncomputable section
namespace UV.HarmonicExit
open MeasureTheory Set Real PauliCut
open scoped Interval

theorem dirac_factor {m E v : ℝ} (hE : 0<E) (hc : m^2+v≤E^2) :
    dirac m E v = beta m E v*(2*E^2+m^2+v)/(24*π^2*E^2) := by
  have sq := beta_sq hE hc
  unfold dirac cutPolynomial
  simp only [add_zero,map_one,map_zero,mul_zero,zero_sub]
  field_simp at sq ⊢
  linear_combination -24*beta m E v*sq

theorem dirac_from_pole {m E v : ℝ} (hm : 0<m) (hE : 0<E) (hv : 0≤v)
    (hc : m^2+v<E^2) : twistedCut m E v 1 0 = dirac m E v := twisted_cut hm hE hv hc 1 0

theorem shifted_ratio {m E : ℝ} (hm : 0<m) (he : m<E) {x : ℝ}
    (hx : x≤E^2/m^2-1) :
    let τ := E^2/m^2
    dirac m E (m^2*x)/dirac m E 0 = (1+x/(2*τ+1))*sqrt (1-x/(τ-1)) := by
  intro τ
  have ep := hm.trans he
  have U := (sq_lt_sq₀ hm.le ep.le).mpr he
  have mp := sq_pos_of_pos hm
  have et := sq_pos_of_pos ep
  have t : 1<τ := (one_lt_div mp).mpr U
  have phys : m^2+m^2*x≤E^2 := by
    have aux := (le_div_iff₀ mp).mp (show 1+x≤E^2/m^2 by linarith)
    linarith
  have b0 : 0<beta m E 0 := by unfold beta; rw [add_zero]; exact sqrt_pos.mpr (sub_pos.mpr ((div_lt_one et).mpr U))
  have speed : beta m E (m^2*x)=beta m E 0*sqrt (1-x/(τ-1)) := by
    unfold beta; rw [add_zero,←sqrt_mul (sub_nonneg.mpr ((div_le_one et).mpr U.le))]
    congr 1
    have den : τ-1=(E^2-m^2)/m^2 := by dsimp [τ]; field_simp
    rw [den]; field_simp [sub_ne_zero.mpr U.ne']; ring
  rw [dirac_factor ep phys,dirac_factor ep (by linarith : m^2+0≤E^2),speed,add_zero]
  dsimp [τ]
  have pos : 2*(E^2/m^2)+1≠0 := by positivity
  field_simp [b0.ne',pos]

/-- Normalized by the unshifted spinor density at the same energy. -/
def ratio (m E : ℝ) := closedCut (m^2) (E^2-m^2) (massLoss m E 1 0)/dirac m E 0

theorem optical_ratio {m E : ℝ} (hm : 0<m) (he : m<E) :
    let τ := E^2/m^2
    let U := τ-1
    ratio m E = if 2<τ then
      1-∫ x in 1..U,(2/x^3)*(1+x/(2*τ+1))*sqrt (1-x/U)
    else 1 := by
  intro τ U
  have mp := sq_pos_of_pos hm
  have ep := hm.trans he
  have bound := (sq_lt_sq₀ hm.le ep.le).mpr he
  have t : 1<τ := (one_lt_div mp).mpr bound
  have pos : 0<dirac m E 0 := by
    rw [dirac_factor ep (by linarith)]
    have : 0<beta m E 0 := by unfold beta; rw [add_zero]; exact sqrt_pos.mpr (sub_pos.mpr ((div_lt_one (sq_pos_of_pos ep)).mpr bound))
    positivity
  have mass : m^2*U=E^2-m^2 := by dsimp [U,τ]; field_simp
  have cut := channel_cut hm he mp (dirac_on hm he)
  unfold ratio
  by_cases h : 2<τ
  · rw [if_pos h,cut.1,if_pos (by have := (lt_div_iff₀ mp).mp h; linarith : m^2<E^2-m^2),
      sub_div,div_self pos.ne',←intervalIntegral.integral_div]
    congr 1
    let f := fun v => exitDensity (m^2) v*dirac m E v/dirac m E 0
    change (∫ v in m^2..E^2-m^2,f v)=_
    have subst := intervalIntegral.smul_integral_comp_mul_left (a:=1) (b:=U) f (m^2)
    rw [mul_one,mass,smul_eq_mul,←intervalIntegral.integral_const_mul] at subst
    rw [←subst]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by dsimp [U]; linarith)]
    intro x hx
    have xp : 0<x := zero_lt_one.trans_le hx.1
    calc m^2*f (m^2*x) = (2/x^3)*(dirac m E (m^2*x)/dirac m E 0) := by
           dsimp [f,exitDensity]; field_simp
         _ = _ := by rw [shifted_ratio hm he hx.2]; ring
  · rw [if_neg h,cut.2.1 (by have := (div_le_iff₀ mp).mp (le_of_not_gt h); linarith),div_self pos.ne']

/-- Above the heavy threshold the exact light-normalized ratio remains
positive. Its lower bound is the heavy probability still kinematically closed. -/
theorem optical_ratio_bounds {m E : ℝ} (hm : 0<m) (he : m<E) (h : 2<E^2/m^2) :
    let U := E^2/m^2-1
    1/U^2 ≤ ratio m E ∧ ratio m E<1 := by
  let τ := E^2/m^2
  intro U
  have u : 1<U := by dsimp [U]; linarith
  have ep := hm.trans he
  have mp := sq_pos_of_pos hm
  have pos : 0<dirac m E 0 := by
    rw [dirac_factor ep (by linarith [(sq_lt_sq₀ hm.le ep.le).mpr he])]
    have : 0<beta m E 0 := by unfold beta; rw [add_zero]; exact sqrt_pos.mpr (sub_pos.mpr ((div_lt_one (sq_pos_of_pos ep)).mpr ((sq_lt_sq₀ hm.le ep.le).mpr he)))
    positivity
  refine ⟨?_,(div_lt_one pos).mpr ((channel_cut hm he mp (dirac_on hm he)).2.2
    (by have := (lt_div_iff₀ mp).mp h; linarith))⟩
  rw [optical_ratio hm he,if_pos h]
  let k := fun x : ℝ => 2/x^3
  let W := fun x : ℝ => (1+x/(2*τ+1))*sqrt (1-x/U)
  change 1/U^2 ≤ 1-∫ x in 1..U,k x*(1+x/(2*τ+1))*sqrt (1-x/U)
  have kc : ContinuousOn k (uIcc 1 U) := by
    rw [uIcc_of_le u.le]; exact continuousOn_const.div (continuous_id.pow 3).continuousOn
      (fun x hx => pow_ne_zero 3 (zero_lt_one.trans_le hx.1).ne')
  have wc : Continuous W := by unfold W; fun_prop
  have norm (x : ℝ) (hx : x∈Icc 1 U) : W x≤1 := by
    let y := x/U
    have xp := zero_lt_one.trans_le hx.1
    have up := zero_lt_one.trans u
    have yp : 0≤y := (div_pos xp up).le
    have yt : y≤1 := (div_le_one up).mpr hx.2
    have sq := sq_sqrt (sub_nonneg.mpr yt)
    have cap : sqrt (1-y) ≤ 1-y/2 := by
      nlinarith [sqrt_nonneg (1-y),sq_nonneg y]
    have factor : x/(2*τ+1)≤y/2 := by
      change x/(2*τ+1)≤(x/U)/2
      rw [div_div]
      apply div_le_div_of_nonneg_left xp.le (by positivity)
      change (τ-1)*2≤2*τ+1; linarith
    calc W x ≤ (1+y/2)*sqrt (1-y) := mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _)
         _ ≤ (1+y/2)*(1-y/2) := mul_le_mul_of_nonneg_left cap (by linarith)
         _ ≤ 1 := by nlinarith [sq_nonneg y]
  have bound := intervalIntegral.integral_mono_on u.le ((kc.mul wc.continuousOn).intervalIntegrable (μ:=volume)) (kc.intervalIntegrable (μ:=volume))
    (fun x hx => mul_le_of_le_one_right (by dsimp [k]; have := zero_lt_one.trans_le hx.1; positivity) (norm x hx))
  have d (x : ℝ) (hx : x∈uIcc 1 U) : HasDerivAt (fun t : ℝ => -(1/t)^2) (k x) x := by
    rw [uIcc_of_le u.le] at hx
    have xp := zero_lt_one.trans_le hx.1
    convert (((hasDerivAt_const x 1).div (hasDerivAt_id x) xp.ne').pow 2).neg using 1
    dsimp [k]; field_simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d kc.intervalIntegrable] at bound
  dsimp [W] at bound
  simp only [one_div,inv_one,one_pow,sub_neg_eq_add,inv_pow] at bound
  rw [one_div]; simp_rw [mul_assoc]; linarith only [bound]

end UV.HarmonicExit
