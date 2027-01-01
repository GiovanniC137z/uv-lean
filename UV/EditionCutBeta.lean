import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import UV.EditionCutRecords

/-! The first nonzero optical correction at each positive record count.
The real Euler integral is used at the specific arguments (k+1,3/2). -/
noncomputable section
namespace UV.EditionCut
open MeasureTheory Set Real Metric Filter EditionMass PauliCut HarmonicExit
open scoped Topology
variable {n : ℕ} (L : ℝ) (i : Fin n) (k : ℕ) {m : ℝ}

def euler : ℝ := ∫ s in (0:ℝ)..1, s^k * √(1-s)

theorem beta_value :
    (euler k : ℂ) = Complex.betaIntegral ((k:ℂ)+1) (3/2) := by
  rw [euler,← intervalIntegral.integral_ofReal,Complex.betaIntegral]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le zero_le_one] at hs
  dsimp only
  rw [Complex.ofReal_mul,Complex.ofReal_pow,sqrt_eq_rpow,Complex.ofReal_cpow (sub_nonneg.mpr hs.2),
    Complex.ofReal_sub,Complex.ofReal_one,add_sub_cancel_right,Complex.cpow_natCast]
  norm_num

def R (m U v : ℝ) :=
  let z := max 0 U
  (3-(z-v)/(m^2+z))/(24*π^2*twNorm m z)

theorem dirac_scaled {U v : ℝ} (hm : 0<m) (hu : 0≤U) (hv : v≤U) :
    dirac m (twNorm m U) v = √(U-v)*R m U v := by
  have hp : 0 < twNorm m U := by unfold twNorm; positivity
  have hω : twNorm m U ^ 2=m^2+U := sq_sqrt (by positivity)
  have he : beta m (twNorm m U) v=√(U-v)/twNorm m U := by
    rw [beta,hω,show 1-(m^2+v)/(m^2+U)=(U-v)/(m^2+U) by field_simp;ring,
      sqrt_div (sub_nonneg.mpr hv)]
    rfl
  have h2 := beta_sq hp (show m^2+v≤twNorm m U ^ 2 by linarith)
  rw [hω,show 1-(m^2+v)/(m^2+U)=(U-v)/(m^2+U) by field_simp;ring] at h2
  simp only [dirac,cutPolynomial,R,add_zero,map_one,map_zero,mul_zero,zero_sub,
    max_eq_right hu]
  rw [show (3:ℕ)=2+1 by decide,pow_succ (beta _ _ _) 2,h2,he]
  ring

theorem R_cont (hm : 0<m) : Continuous (fun x : ℝ × ℝ => R m x.1 x.2) := by
  unfold R twNorm
  dsimp only
  fun_prop (disch := intro x; positivity)

def integralFactor (m U : ℝ) :=
  ∫ s in (0:ℝ)..1, s^k * H L i k (U*s) * R m U (U*s) * √(1-s)

theorem factor_cont (hm : 0<m) : Continuous (integralFactor L i k m) := by
  unfold integralFactor
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  have hs : Continuous (fun x : ℝ × ℝ => x.1*x.2) := continuous_fst.mul continuous_snd
  exact ((((continuous_snd.pow k).mul ((H_cont L i k).comp hs)).mul
    ((R_cont hm).comp (continuous_fst.prodMk hs))).mul (continuous_const.sub continuous_snd).sqrt)

theorem factor_zero (m : ℝ) :
    integralFactor L i k m 0 = euler k * H L i k 0 * R m 0 0 := by
  rw [integralFactor,euler,←intervalIntegral.integral_mul_const,←intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [zero_mul]
  ring

theorem delta_integral {U : ℝ} (hm : 0<m) (hu : 0<U) :
    closed L i k m U = √U * R m U 0 + U^(k+1) * √U * integralFactor L i k m U := by
  rw [integrated L i k hm hu,dirac_scaled hm hu.le hu.le,sub_zero]
  congr 1
  have he := intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=1)
    (fun v => v^k*H L i k v * dirac m (twNorm m U) v) U
  rw [smul_eq_mul,mul_zero,mul_one] at he
  rw [←he,integralFactor,←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le zero_le_one] at hs
  dsimp only
  rw [dirac_scaled hm hu.le (mul_le_of_le_one_right hu.le hs.2),
    show U-U*s=U*(1-s) by ring,sqrt_mul hu.le,mul_pow,pow_succ]
  ring

/-- p = k+1, B(p,3/2) is written as its defining Euler integral.
The limit uses exactly (c U)^p in the denominator. -/
theorem contact_limit (hm : 0<m) (hL : 0<L) :
    let c := L^2/((n:ℝ)+2)
    Tendsto (fun U => ((closed L i k m U)/dirac m (twNorm m U) 0 - 1)/(c*U)^(k+1))
      (𝓝[>] 0) (𝓝 (-2*((k:ℝ)+1)*euler k)) := by
  intro c
  have hc : 0<c := by unfold c; positivity
  have hr : 0<R m 0 0 := by simp [R,twNorm,sqrt_sq hm.le]; positivity
  have hs : Continuous (fun U => R m U 0) := (R_cont hm).comp (continuous_id.prodMk continuous_const)
  have ht := ((factor_cont L i k hm).tendsto 0).div
    (((continuous_const (y:=c^(k+1))).mul hs).tendsto 0)
      (show c^(k+1) * R m 0 0 ≠ 0 by positivity)
  have lim : integralFactor L i k m 0 / (c^(k+1)*R m 0 0) = -2*((k:ℝ)+1)*euler k := by
    rw [factor_zero,H_zero]
    change euler k * (-2*((k:ℝ)+1)*c^(k+1)) * R m 0 0 / _ = _
    field_simp
  rw [←lim]
  apply (ht.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))).congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    ((hs.tendsto 0).eventually (lt_mem_nhds hr))] with U hu hR
  change 0 < U at hu
  change 0 < R m U 0 at hR
  change integralFactor L i k m U / (c^(k+1)*R m U 0) = _
  rw [delta_integral L i k hm hu,dirac_scaled hm hu.le hu.le,sub_zero,mul_pow]
  field_simp
  ring

end UV.EditionCut
