import UV.MeasuredFinishPair
import UV.HarmonicExitResolvent

/-! Signed harmonic spectral trace of the constant and resolvent
terms of the radial soft coefficient. Here a=m² and z=x+a. -/
noncomputable section
namespace UV.MeasuredFinish
open MeasureTheory Set Real Filter HarmonicExit DiracTransfer
open scoped Topology

def harmonicB (a z : ℝ) := 1/z - ∫ v in Ioi a, exitDensity a v / (z+v)
def harmonicV (a x : ℝ) :=
  let T := (1-ballMark ((x+a)/a)^2)/(x+a)
  1-x*(T+a*T^2)

theorem signedConstant {a : ℝ} (ha : 0<a) (C : ℝ) :
    C - (∫ v in Ioi a, C*exitDensity a v) = 0 := by
  rw [integral_const_mul,exit_probability ha le_rfl,div_self (by positivity),mul_one,sub_self]

theorem harmonic_b {a z : ℝ} (ha : 0<a) (hz : 0<z) :
    harmonicB a z = 2*a/z^2*(1-a/z*log (1+z/a)) := by
  let F := fun v => 2*a^2/z^3*(-log (1+z/v) + z/v - (z/v)^2/2)
  have d (v : ℝ) (hv : v∈Ici a) :
      HasDerivAt F (exitDensity a v/(z+v)) v := by
    have hp := ha.trans_le hv
    have r := (hasDerivAt_const v z).div (hasDerivAt_id' v) hp.ne'
    have l := (r.const_add 1).log (by simp only [Pi.div_apply]; positivity)
    convert ((l.neg.add r).sub ((r.pow 2).div_const 2)).const_mul (2*a^2/z^3) using 1
    simp only [exitDensity,Pi.div_apply]
    field_simp; ring_nf; field_simp; ring
  have h : Tendsto (fun v : ℝ => z/v) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hl : Tendsto F atTop (𝓝 0) := by
    have hh := ((tendsto_const_nhds (x:=(1:ℝ))).add h).log (by norm_num)
    simpa [F] using (((hh.neg.add h).sub ((h.pow 2).div_const 2)).const_mul (2*a^2/z^3))
  unfold harmonicB
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' d (fun v hv => by
    have := ha.trans hv; unfold exitDensity; positivity) hl]
  unfold F
  field_simp; ring

theorem harmonic_b_bounds {a z : ℝ} (ha : 0<a) (hz : 0<z) :
    0<harmonicB a z ∧ harmonicB a z ≤ 2*a/z^2 := by
  rw [harmonic_b ha hz]
  have hk : a/z*log (1+z/a) < 1 := by
    have h := log_lt_sub_one_of_pos (by positivity : 0<1+z/a)
      (by linarith [div_pos hz ha] : 1+z/a≠1)
    apply lt_of_lt_of_eq (mul_lt_mul_of_pos_left h (by positivity : 0<a/z))
    field_simp; ring
  have hn : 0≤a/z*log (1+z/a) :=
    mul_nonneg (by positivity) (log_nonneg (le_add_of_nonneg_right (by positivity)))
  exact ⟨mul_pos (by positivity) (sub_pos.mpr hk),
    mul_le_of_le_one_right (by positivity) (sub_le_self _ hn)⟩

theorem harmonic_v_bounds {a x : ℝ} (ha : 0<a) (hx : 0≤x) :
    a^2/(x+a)^2 ≤ harmonicV a x ∧ harmonicV a x ≤ 1 := by
  let r := (x+a)/a
  have hb : |ballMark r|≤1 :=
    (Complex.abs_re_le_norm _).trans (normal_shell_characteristic_le_one _)
  let T := (1-ballMark r^2)/(x+a)
  have hl : 0≤T := div_nonneg (sub_nonneg.mpr (by nlinarith [sq_abs (ballMark r),sq_nonneg (1-|ballMark r|),pow_le_one₀ (abs_nonneg (ballMark r)) hb (n:=2)]))
    (by positivity)
  have hu : T ≤ 1/(x+a) := div_le_div_of_nonneg_right (sub_le_self _ (sq_nonneg _)) (by positivity)
  change _ ≤ 1-x*(T+a*T^2) ∧ 1-x*(T+a*T^2) ≤ _
  refine ⟨?_,sub_le_self _ (by positivity)⟩
  have he : a^2/(x+a)^2 = 1-x*(1/(x+a)+a*(1/(x+a))^2) := by field_simp; ring
  rw [he]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (add_le_add hu (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hu _) ha.le)) hx) _

theorem harmonic_maxwell {a : ℝ} (ha : 0<a) :
    IntegrableOn (fun x => harmonicV a x * harmonicB a (x+a)) (Ioi 0) ∧
      0<4/3 * ∫ x in Ioi 0, harmonicV a x * harmonicB a (x+a) := by
  have hd (x : ℝ) (hx : x∈Ici (0:ℝ)) :
      HasDerivAt (fun y => -(2*a)/(y+a)) (2*a/(x+a)^2) x := by
    have hp := add_pos_of_nonneg_of_pos (show 0≤x from hx) ha
    convert (hasDerivAt_const x (-(2*a))).div ((hasDerivAt_id' x).add_const a) hp.ne' using 1
    ring
  have hi := integrableOn_Ioi_deriv_of_nonneg' hd (fun x _ => by positivity)
    (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_id))
  let f := fun x => harmonicV a x * harmonicB a (x+a)
  have hf (x : ℝ) (hx : 0<x) : 0<f x := mul_pos
    (lt_of_lt_of_le (by positivity) (harmonic_v_bounds ha hx.le).1)
    (harmonic_b_bounds ha (add_pos hx ha)).1
  have hm : AEStronglyMeasurable f (volume.restrict (Ioi 0)) := by
    have hb : Measurable ballMark := by
      unfold ballMark
      have ev : (fun u : ℝ => EuclideanSpace.single (0:Fin 248) u) =
          fun u : ℝ => u • EuclideanSpace.single (0:Fin 248) (1:ℝ) := by
        ext u i; simp [EuclideanSpace.single_apply]
      exact Complex.continuous_re.measurable.comp (normal_shell_characteristic_continuous.measurable.comp
        (show Measurable (fun u : ℝ => EuclideanSpace.single (0:Fin 248) u) by rw [ev]; fun_prop))
    apply AEStronglyMeasurable.congr (f:=fun x => harmonicV a x *
      (2*a/(x+a)^2*(1-a/(x+a)*log (1+(x+a)/a))))
    · apply Measurable.aestronglyMeasurable
      have : Measurable log := measurable_log
      unfold harmonicV; fun_prop
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact congrArg (harmonicV a x * ·) (harmonic_b ha (add_pos hx ha)).symm
  have fi : IntegrableOn f (Ioi 0) := by
    apply hi.mono' hm
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [norm_eq_abs,abs_of_pos (hf x hx)]
    have b := harmonic_b_bounds ha (add_pos hx ha)
    exact (mul_le_of_le_one_left b.1.le (harmonic_v_bounds ha hx.le).2).trans b.2
  refine ⟨fi,mul_pos (by norm_num) ?_⟩
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => (hf x hx).le) fi).mpr
  rw [inter_eq_self_of_subset_right (show Ioi 0 ⊆ Function.support f from fun x hx => (hf x hx).ne')]
  exact isOpen_Ioi.measure_pos volume nonempty_Ioi

end UV.MeasuredFinish
