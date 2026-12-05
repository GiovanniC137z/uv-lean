import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! The coherent sphere's squared normal profile and its heavy exit law,
in the manuscript's squared-mass coordinate. -/
noncomputable section
namespace UV.HarmonicExit
open MeasureTheory Filter Set Real
open scoped Topology Interval

def weight (a v : ℝ) := if v ≤ a then 1 else a^2/v^2

def exitDensity (a v : ℝ) := 2*a^2/v^3

def twicePhi (a z : ℝ) := ∫ v in Ioi 0, weight a v/(z+v)

private def tailPrimitive (a z v : ℝ) :=
  a^2/z^2*log (1+z/v)-a^2/z*(1/v)

private theorem tail_deriv (a : ℝ) {z v : ℝ} (hz : 0<z) (hv : 0<v) :
    HasDerivAt (tailPrimitive a z) (a^2/v^2/(z+v)) v := by
  unfold tailPrimitive
  convert (((((hasDerivAt_const v z).div (hasDerivAt_id v) hv.ne').const_add 1).log
    (show 1+z/v≠0 by positivity)).const_mul (a^2/z^2)).sub
    (((hasDerivAt_const v 1).div (hasDerivAt_id v) hv.ne').const_mul (a^2/z)) using 1
  dsimp; field_simp; ring

private theorem tail_limit (a z : ℝ) : Tendsto (tailPrimitive a z) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x:=z)).mul tendsto_inv_atTop_zero
  have hl := (Real.continuousAt_log (x:=1) one_ne_zero).tendsto.comp
    (show Tendsto (fun v : ℝ => 1+z/v) atTop (𝓝 1) by
      simpa [div_eq_mul_inv] using h.const_add 1)
  unfold tailPrimitive
  simpa [one_div] using (hl.const_mul (a^2/z^2)).sub (tendsto_inv_atTop_zero.const_mul (a^2/z))

theorem exit_probability {a t : ℝ} (ha : 0<a) (ht : a≤t) :
    (∫ v in Ioi t, exitDensity a v)=a^2/t^2 := by
  have pos := ha.trans_le ht
  have d (v : ℝ) (hv : v∈Ici t) : HasDerivAt (fun s : ℝ => -a^2*(1/s)^2) (exitDensity a v) v := by
    have vp := pos.trans_le hv
    convert ((((hasDerivAt_const v 1).div (hasDerivAt_id v) vp.ne').pow 2).const_mul (-a^2)) using 1
    dsimp [exitDensity]; field_simp; ring
  have lim := (tendsto_inv_atTop_zero.pow 2).const_mul (-a^2)
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' d (fun x hx => by unfold exitDensity; have := pos.trans hx; positivity)
    (by simpa [one_div] using lim)]
  ring

private theorem heavy_tail {a z : ℝ} (ha : 0<a) (hz : 0<z) :
    IntegrableOn (fun v => a^2/v^2/(z+v)) (Ioi a) ∧
    (∫ v in Ioi a,a^2/v^2/(z+v))= -tailPrimitive a z a := by
  have d := fun v (h : v∈Ici a) => tail_deriv a hz (ha.trans_le h)
  have pos (v : ℝ) (h : v∈Ioi a) : 0≤a^2/v^2/(z+v) := by have := ha.trans h; positivity
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' d pos (tail_limit a z),
    by simpa using integral_Ioi_of_hasDerivAt_of_nonneg' d pos (tail_limit a z)⟩

theorem harmonic_log {a z : ℝ} (ha : 0<a) (hz : 0<z) :
    twicePhi a z = log (1+a/z)+a/z-a^2/z^2*log (1+z/a) := by
  have d (v : ℝ) (hv : v∈uIcc 0 a) : HasDerivAt (fun t => log (z+t)) (1/(z+v)) v := by
    rw [uIcc_of_le ha.le] at hv
    simpa [one_div] using (((hasDerivAt_id v).const_add z).log (ne_of_gt (add_pos_of_pos_of_nonneg hz hv.1)))
  have cont : ContinuousOn (fun v : ℝ => 1/(z+v)) (uIcc 0 a) := by
    rw [uIcc_of_le ha.le]; exact continuousOn_const.div (continuous_const.add continuous_id).continuousOn
      (fun x hx => (add_pos_of_pos_of_nonneg hz hx.1).ne')
  have low := intervalIntegral.integral_eq_sub_of_hasDerivAt d (cont.intervalIntegrable (μ:=volume))
  rw [intervalIntegral.integral_of_le ha.le,add_zero] at low
  have eqL : Set.EqOn (fun v => weight a v/(z+v)) (fun v => 1/(z+v)) (Ioc 0 a) :=
    fun x hx => by simp [weight,hx.2]
  have eqH : Set.EqOn (fun v => weight a v/(z+v)) (fun v => a^2/v^2/(z+v)) (Ioi a) :=
    fun x hx => by simp [weight,not_le.mpr (show a<x from hx)]
  obtain ⟨it,tail⟩ := heavy_tail ha hz
  have disj : Disjoint (Ioc 0 a) (Ioi a) := Set.disjoint_left.mpr fun x h k => (not_lt.mpr h.2) k
  unfold twicePhi
  rw [←Ioc_union_Ioi_eq_Ioi ha.le,setIntegral_union disj
    measurableSet_Ioi ((cont.intervalIntegrable (μ:=volume)).1.congr_fun eqL.symm measurableSet_Ioc)
    (it.congr_fun eqH.symm measurableSet_Ioi),setIntegral_congr_fun measurableSet_Ioc eqL,
    setIntegral_congr_fun measurableSet_Ioi eqH,low,tail]
  rw [show 1+a/z=(z+a)/z by field_simp,Real.log_div (by positivity) hz.ne']
  unfold tailPrimitive; field_simp; ring

theorem relative_spectrum {a z : ℝ} (ha : 0<a) (hz : 0<z) :
    twicePhi a z = ∫ v in Ioi a, log ((z+v)/z)*exitDensity a v := by
  let F := fun v : ℝ => tailPrimitive a z v - (a^2/v^2)*log ((z+v)/z)
  have d (v : ℝ) (h : v∈Ici a) : HasDerivAt F (log ((z+v)/z)*exitDensity a v) v := by
    have vp := ha.trans_le h
    convert (tail_deriv a hz vp).sub (((hasDerivAt_const v (a^2)).div ((hasDerivAt_id v).pow 2)
      (by dsimp; positivity)).mul (((((hasDerivAt_id v).const_add z).div_const z)).log (by dsimp; positivity))) using 1
    dsimp [exitDensity]; field_simp; ring
  have nonneg (v : ℝ) (h : 0≤v) : 0≤log ((z+v)/z) :=
    log_nonneg ((one_le_div hz).mpr (by linarith))
  have bound : Tendsto (fun v : ℝ => a^2/v^2*log ((z+v)/z)) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ (show Tendsto (fun v : ℝ => (a^2/z)*v⁻¹) atTop (𝓝 0) by
      simpa using tendsto_inv_atTop_zero.const_mul (a^2/z))
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with v hv using mul_nonneg (by positivity) (nonneg v hv.le)
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with v hv
      calc _ ≤ a^2/v^2*(((z+v)/z)-1) := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity)) (by positivity)
           _ = _ := by field_simp; ring
  have lim : Tendsto F atTop (𝓝 0) := by simpa [F] using (tail_limit a z).sub bound
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' d (fun v h => mul_nonneg (nonneg v (ha.trans h).le)
    (by unfold exitDensity; have := ha.trans h; positivity)) lim,harmonic_log ha hz]
  dsimp [F,tailPrimitive]
  rw [show (z+a)/z=1+a/z by field_simp]
  field_simp; ring

end UV.HarmonicExit
