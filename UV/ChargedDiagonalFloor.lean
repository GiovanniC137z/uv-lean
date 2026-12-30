import UV.ChargedRadialMoments

/-! A lower bound for the return kernel without constructing a path law.
Most heat mass is within O(√t) once the loss budget is small. -/

noncomputable section
open Real Filter MeasureTheory Set
open UV.CollarEigenmode UV.ChargedBridge UV.ExpandedRadialOperator UV.ExpandedPositiveHeatGreen
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped RealInnerProductSpace Topology ENNReal
namespace UV.ChargedSurvival

private instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure,volume_Ioc]⟩

def band (r t : ℝ) := Icc (r-4*√t) (r+4*√t)

theorem scalar_band {r t x k : ℝ} (ht : 0<t) (hk : 0≤k) :
    k ≤ 8*√t*k^2 + (band r t).indicator (fun _ => 1/(32*√t)) x +
      k*(x-r)^2/(16*t) := by
  have hs := sqrt_pos.mpr ht
  by_cases hx : x∈band r t
  · rw [indicator_of_mem hx]
    apply le_add_of_le_of_nonneg _ (by positivity)
    apply (sub_le_iff_le_add').mp
    rw [le_div_iff₀ (by positivity : 0<32*√t)]
    nlinarith only [sq_nonneg (16*√t*k-1)]
  rw [indicator_of_notMem hx,add_zero]
  apply le_add_of_nonneg_of_le (by positivity)
  rw [le_div_iff₀ (by positivity : 0<16*t)]
  apply mul_le_mul_of_nonneg_left _ hk
  have hs' : 16*t=(4*√t)^2 := by rw [mul_pow,sq_sqrt ht.le]; ring
  rw [hs',←sq_abs (x-r)]
  apply pow_le_pow_left₀ (by positivity)
  by_contra! h
  obtain ⟨h1,h2⟩ := abs_lt.mp h
  exact hx ⟨by linarith,by linarith⟩

theorem band_integral (r : ℝ) {t : ℝ} (ht : 0<t) :
    (∫ x, (band r t).indicator (fun _ => 1/(32*√t)) x ∂radialMeasure) ≤ 1/4 := by
  have h := sqrt_pos.mpr ht
  rw [integral_indicator (show MeasurableSet (band r t) from measurableSet_Icc),
    setIntegral_const,smul_eq_mul,Measure.real]
  have hle : radialMeasure (band r t) ≤ volume (band r t) := Measure.restrict_le_self _
  have hb : ((volume (band r t)).toReal) = 8*√t := by
    rw [band,volume_Icc,ENNReal.toReal_ofReal (by linarith)]
    ring
  apply (mul_le_mul_of_nonneg_right (ENNReal.toReal_mono
    (by unfold band; simp [volume_Icc]) hle) (by positivity : 0≤1/(32*√t))).trans_eq
  rw [hb]
  field_simp
  ring


theorem band_concentration {t r : ℝ} {K : ℝ → ℝ} (ht : 0<t) (hc : Continuous K)
    (hk : ∀ x ∈ Ioc (0:ℝ) 1, 0 ≤ K x) (hm : 3/4 ≤ ∫ x,K x ∂radialMeasure)
    (hv : (∫ x,K x*(x-r)^2 ∂radialMeasure) ≤ 2*t) :
    1/(32*√t) ≤ ∫ x,K x^2 ∂radialMeasure := by
  have ih := interval_int hc
  have i1 := interval_int (hc.pow 2)
  have i2 : Integrable (fun x => K x*(x-r)^2) radialMeasure := interval_int (hc.mul (by fun_prop))
  have i3 := (integrable_const (μ:=radialMeasure) (1/(32*√t))).indicator
    (show MeasurableSet (band r t) from measurableSet_Icc)
  have h := integral_mono_ae ih (((i1.const_mul (8*√t)).add i3).add (i2.div_const (16*t)))
    ((ae_restrict_mem measurableSet_Ioc).mono fun x hx => scalar_band ht (r:=r) (x:=x) (hk x hx))
  simp only [integral_add' ((i1.const_mul (8*√t)).add i3) (i2.div_const (16*t)),
    integral_add' (i1.const_mul (8*√t)) i3,integral_const_mul,integral_div] at h
  have hv' := div_le_div_of_nonneg_right hv (show 0≤16*t by positivity)
  rw [show 2*t/(16*t)=1/8 by field_simp;ring] at hv'
  rw [div_le_iff₀ (by positivity : 0<32*√t)]
  linarith only [hm,h,hv',band_integral r ht]

theorem diagonal_lower {J : AngularCharge} (b : ChargedBasis J)
    {t r : ℝ} (ht : 0<t) (hr : r∈Ioc 0 (1/2)) (h : t*loss J r ≤ 1/4) :
    1/(32*√t) ≤ (data b).heatKernel t r r := by
  have h1 : r∈Ioc (0:ℝ) 1 := ⟨hr.1,by linarith [hr.2]⟩
  let s := t/2
  have hs : 0<s := half_pos ht
  let d := data b
  have hm : 3/4 ≤ survival d s r :=
    le_trans (by dsimp [s];linarith only [h]) (row_lower b hs hr)
  have hc := band_concentration hs (row_cont d hs r)
    (d.heatKernel_nonnegative hs r h1) hm (second_moment b hs h1)
  refine (div_le_div_of_nonneg_left zero_le_one (by positivity : 0<32*√s)
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (half_le_self ht.le)) (by norm_num))).trans
    (hc.trans_eq ?_)
  have he := compose d hs hs r r
  rw [show s+s=t from add_halves t] at he
  rw [he]
  exact integral_congr_ae (.of_forall fun x => by dsimp only; rw [symmetry d hs x r,sq])

end UV.ChargedSurvival
