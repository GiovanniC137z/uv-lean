import UV.RevisionJointHeatMoments
import UV.RevisionJointHeatTail
import UV.LaplaceMellinMoments
import UV.DepthMonotonicity

/-! The dimensional heat measure on one virtual edge with the two-ended transfer
at depth `r`. The auxiliary mass changes the large-depth inverse moments. -/

noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Topology

namespace UV.RevisionJointHeat

/-- Lebesgue density on the positive lapse axis. -/
def shiftedLapseDensity (r M t : ℝ) : ℝ :=
  r * exp (2*r*M) / sqrt π * t^(-(3:ℝ)/2) * exp (-r^2/t - M^2*t)

private theorem density_change_of_scale {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (M : ℝ) :
    oqedDensity (2*r*M) t = (2*r)^2 * shiftedLapseDensity r M ((2*r)^2*t) := by
  have h : 0 < 2*r := by positivity
  have hp : ((2*r)^2)^(-(3:ℝ)/2) = ((2*r)^3)⁻¹ := by
    rw [← Real.rpow_natCast (2*r) 2, ← Real.rpow_mul h.le]
    norm_num [show (2:ℝ)*(-(3:ℝ)/2) = -3 by norm_num, Real.rpow_neg h.le]
  have he : -r^2/((2*r)^2*t) - M^2*((2*r)^2*t) =
      -((2*r*M)^2*t) - 1/(4*t) := by field_simp; ring
  rw [shiftedLapseDensity, he, Real.mul_rpow (sq_nonneg _) ht.le, hp]
  unfold oqedDensity oqedDensityCore
  field_simp

/-- The pushforward defining the O-QED measure gives the dimensional density,
including its Jacobian, for arbitrary measurable tests. -/
theorem shifted_lapse_law {r : ℝ} (hr : 0 < r) (M : ℝ) :
    oqedHeatMeasure (2*r) M = (volume.restrict (Ioi 0)).withDensity
      (fun t => ENNReal.ofReal (shiftedLapseDensity r M t)) := by
  let s := (2*r)^2
  have hs : 0 < s := by dsimp [s]; positivity
  have hpre : (fun t : ℝ => s*t) ⁻¹' Ioi 0 = Ioi 0 := by
    ext t
    exact mul_pos_iff_of_pos_left hs
  have hmap : (volume.restrict (Ioi 0)).map (fun t : ℝ => s*t) =
      ENNReal.ofReal s⁻¹ • volume.restrict (Ioi 0) := by
    rw [← hpre, ← Measure.restrict_map (measurable_const_mul s) measurableSet_Ioi,
      Real.map_volume_mul_left hs.ne', abs_of_pos (inv_pos.mpr hs), Measure.restrict_smul, hpre]
  have hd : Measurable (fun t => ENNReal.ofReal (shiftedLapseDensity r M t)) := by
    unfold shiftedLapseDensity; fun_prop
  apply Measure.ext_of_lintegral
  intro f hf
  change (∫⁻ t, f t ∂(oqedMeasure (2*r*M)).map (fun t => s*t)) = _
  rw [lintegral_map hf (measurable_const_mul s), oqedMeasure,
    lintegral_withDensity_eq_lintegral_mul _ (g := fun t => f (s*t)) (oqedDensity_measurable _).ennreal_ofReal
      (hf.comp (measurable_const_mul s)), lintegral_withDensity_eq_lintegral_mul _ hd hf]
  let g := fun t => ENNReal.ofReal (shiftedLapseDensity r M t) * f t
  have hg : Measurable g := hd.mul hf
  calc
    _ = ∫⁻ t in Ioi 0, ENNReal.ofReal s * g (s*t) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp only [Pi.mul_apply, g]
      rw [density_change_of_scale hr ht M, ENNReal.ofReal_mul hs.le, mul_assoc]
    _ = ENNReal.ofReal s * ∫⁻ t, g t ∂(volume.restrict (Ioi 0)).map (fun t => s*t) := by
      rw [lintegral_map hg (measurable_const_mul s), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = _ := by
      rw [hmap, lintegral_smul_measure, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul hs.le,
        mul_inv_cancel₀ hs.ne', ENNReal.ofReal_one, one_mul]
      rfl

/-- The canonical massless density and its Laplace transform in the same heat variable. -/
theorem massless_lapse_law {r : ℝ} (hr : 0 < r) :
    oqedHeatMeasure (2*r) 0 = (volume.restrict (Ioi 0)).withDensity
      (fun t => ENNReal.ofReal (r / sqrt π * t^(-(3:ℝ)/2) * exp (-r^2/t))) ∧
    ∀ x ≥ 0, laplace (oqedHeatMeasure (2*r) 0) x = exp (-(2*r)*sqrt x) := by
  refine ⟨?_, fun x hx => ?_⟩
  · simpa [shiftedLapseDensity] using shifted_lapse_law hr 0
  · rw [oqedHeatMeasure_laplace (by positivity) hx]
    simp [kernel, depthProfile]

/-- Exact inverse moment of the dimensionful shifted heat measure. -/
theorem shifted_lapse_bessel {r M u : ℝ} (hr : 0 < r) (hM : 0 < M) (hu : 0 < u) :
    inverseMoment (oqedHeatMeasure (2*r) M) u =
      ENNReal.ofReal (2*r*exp (2*r*M)/sqrt π * (M/r)^(u+1/2) *
        modifiedBesselK (u+1/2) (2*r*M)) := by
  have h : 0 < 2*r := by positivity
  rw [oqedHeatMeasure_inverseMoment h, oqedInverseMoment_bessel (by positivity) (by linarith),
    ← ENNReal.ofReal_mul (rpow_nonneg h.le _)]
  have hscale : (2*r)^(-2*u) * (2*(2*r*M))^(u+1/2) = (2*r)*(M/r)^(u+1/2) := by
    rw [show 2*(2*r*M)=(2*r)^2*(M/r) by field_simp,
      Real.mul_rpow (sq_nonneg _) (div_nonneg hM.le hr.le),
      ← Real.rpow_natCast (2*r) 2, ← Real.rpow_mul h.le, ← mul_assoc, ← Real.rpow_add h]
    rw [show -2*u+((2:ℕ):ℝ)*(u+1/2)=(1:ℝ) by push_cast; ring, Real.rpow_one]
  congr 1
  calc
    _ = (2*r)^(-2*u) * (2*(2*r*M))^(u+1/2) *
        (exp (2*r*M)/sqrt π * modifiedBesselK (u+1/2) (2*r*M)) := by ring
    _ = _ := by rw [hscale]; ring

/-- Bessel correction to the large-depth power. -/
private def correction (u z : ℝ) : ℝ :=
  sqrt (2*z) * exp z * modifiedBesselK (u+1/2) z / sqrt π

private theorem correction_limit (u : ℝ) : Tendsto (correction u) atTop (𝓝 1) := by
  unfold correction
  simpa only [div_self (sqrt_pos.mpr pi_pos).ne'] using
    (besselK_scaled_tendsto (u+1/2)).div_const (sqrt π)

private theorem shifted_lapse_corrected {r M u : ℝ} (hr : 0 < r) (hM : 0 < M) (hu : 0 < u) :
    inverseMoment (oqedHeatMeasure (2*r) M) u =
      ENNReal.ofReal ((M/r)^u * correction u (2*r*M)) := by
  rw [shifted_lapse_bessel hr hM hu, correction, Real.rpow_add (div_pos hM hr), ← sqrt_eq_rpow]
  have hs : 2*r*sqrt (M/r) = sqrt (2*(2*r*M)) := by
    calc
      _ = sqrt ((2*r)^2 * (M/r)) := by rw [sqrt_mul (sq_nonneg _), sqrt_sq (by positivity)]
      _ = _ := by congr 1; field_simp
  congr 1
  linear_combination (M/r)^u * exp (2*r*M) * modifiedBesselK (u+1/2) (2*r*M) / sqrt π * hs

private theorem exponential_upper {r M u : ℝ} (hr : 0 < r) (hu : 0 < u) :
    inverseMoment (oqedHeatMeasure (2*r) M) u ≤
      ENNReal.ofReal (exp (2*r*M) * (Gamma (u+1/2)/sqrt π) * r^(-2*u)) := by
  have h : 0 < 2*r := by positivity
  rw [oqedHeatMeasure_inverseMoment h]
  calc
    _ ≤ ENNReal.ofReal ((2*r)^(-2*u)) *
        ENNReal.ofReal (exp (2*r*M) * ((4:ℝ)^u * Gamma (u+1/2) / sqrt π)) :=
      mul_le_mul_left' (oqedInverseMoment_bound _ (by linarith)) _
    _ = _ := by
      rw [← ENNReal.ofReal_mul (rpow_nonneg h.le _), Real.mul_rpow two_pos.le hr.le]
      have hp : (2:ℝ)^(-2*u) * (4:ℝ)^u = 1 := by
        rw [show (4:ℝ) = 2^(2:ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
        simp
      congr 1
      linear_combination exp (2*r*M) * Gamma (u+1/2) / sqrt π * r^(-2*u) * hp

/-- A single constant works for every positive depth and every nonnegative
shift. In particular no exponential in the depth is needed on the tail. -/
theorem shifted_lapse_bound {u : ℝ} (hu : 0 < u) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r M : ℝ}, 0 < r → 0 ≤ M →
      inverseMoment (oqedHeatMeasure (2*r) M) u ≤
        ENNReal.ofReal (C * (r^(-2*u) + (M/r)^u)) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((correction_limit u).eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2)))
  let c := exp (max T 0) * (Gamma (u+1/2)/sqrt π)
  let C := max 2 c
  have hc : 0 ≤ Gamma (u+1/2)/sqrt π := by apply div_nonneg (Gamma_pos_of_pos (by linarith)).le (sqrt_nonneg _)
  have hC : 0 < C := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) (le_max_left _ _)
  refine ⟨C,hC,fun {r M} hr hM => ?_⟩
  have hp : 0 ≤ r^(-2*u) := rpow_nonneg hr.le _
  have hq : 0 ≤ (M/r)^u := rpow_nonneg (div_nonneg hM hr.le) _
  by_cases hsmall : 2*r*M ≤ max T 0
  · refine (exponential_upper hr hu).trans (ENNReal.ofReal_le_ofReal ?_)
    have hb := mul_le_mul_of_nonneg_right (exp_le_exp.mpr hsmall) hc
    have hh : exp (2*r*M) * (Gamma (u+1/2)/sqrt π) ≤ C := hb.trans (le_max_right _ _)
    nlinarith [mul_le_mul_of_nonneg_right hh hp, mul_nonneg hC.le hq]
  · have hlarge := lt_of_not_ge hsmall
    have hpos : 0 < M := lt_of_le_of_ne hM (by
      intro hz
      rw [← hz, mul_zero] at hlarge
      exact (not_lt_of_ge (le_max_right T 0)) hlarge)
    rw [shifted_lapse_corrected hr hpos hu]
    apply ENNReal.ofReal_le_ofReal
    have hb : correction u (2*r*M) ≤ C :=
      (hT _ ((le_max_left _ _).trans hlarge.le)).le.trans (le_max_left _ _)
    nlinarith [mul_le_mul_of_nonneg_left hb hq, mul_nonneg hC.le hp]

/-- Larger auxiliary mass increases every inverse moment. This follows from
the Mellin transform of the actual Laplace multiplier. -/
theorem inverse_lapse_mono_mass {r u M N : ℝ} (hr : 0 < r) (hu : 0 < u)
    (hM : 0 ≤ M) (hMN : M ≤ N) :
    inverseMoment (oqedHeatMeasure (2*r) M) u ≤ inverseMoment (oqedHeatMeasure (2*r) N) u := by
  have ha : 0 < 2*r := by positivity
  have hL (m x : ℝ) (hx : 0 < x) :
      positiveLaplace (oqedHeatMeasure (2*r) m) x = ENNReal.ofReal (kernel (2*r) m x) := by
    rw [positiveLaplace_eq_ofReal_laplace _
      (measure_mono_null Iio_subset_Iic_self (oqedHeatMeasure_nonnegative_support ha m))
      (oqedHeatMeasure_no_atom_zero ha m) hx.le, oqedHeatMeasure_laplace ha.le hx.le]
  apply (ENNReal.mul_le_mul_left (ENNReal.ofReal_ne_zero_iff.mpr (Gamma_pos_of_pos hu))
    ENNReal.ofReal_ne_top).mp
  rw [← laplace_mellin_inverseMoment _ hu, ← laplace_mellin_inverseMoment _ hu]
  apply setLIntegral_mono' measurableSet_Ioi
  intro x hx
  rw [hL M x hx, hL N x hx]
  exact mul_le_mul_left' (ENNReal.ofReal_le_ofReal (kernel_monotone_mass ha.le hM hMN hx.le)) _

/-- At fixed shift the small-depth leading term is exactly the massless moment. -/
theorem shifted_lapse_small_depth {M u : ℝ} (hM : 0 ≤ M) (hu : 0 < u) :
    Tendsto (fun r : ℝ => (inverseMoment (oqedHeatMeasure (2*r) M) u).toReal /
      (Gamma (u+1/2)/sqrt π * r^(-2*u))) (𝓝[>] 0) (𝓝 1) := by
  have hK : 0 < Gamma (u+1/2)/sqrt π :=
    div_pos (Gamma_pos_of_pos (by linarith)) (sqrt_pos.mpr pi_pos)
  have bounds (r : ℝ) (hr : 0 < r) :
      let m := inverseMoment (oqedHeatMeasure (2*r) M) u
      let b := Gamma (u+1/2)/sqrt π * r^(-2*u)
      1 ≤ m.toReal/b ∧ m.toReal/b ≤ exp (2*r*M) := by
    dsimp only
    have hb := mul_pos hK (rpow_pos_of_pos hr (-2*u))
    have hl := inverse_lapse_mono_mass hr hu le_rfl hM
    rw [sharedDepth_inverseMoment hr (by linarith)] at hl
    have hfin := oqedHeatMeasure_inverseMoment_finite (mul_pos two_pos hr) M (by linarith : -(1/2:ℝ)<u)
    have hlo := ENNReal.toReal_mono hfin.ne hl
    rw [ENNReal.toReal_ofReal hb.le] at hlo
    have hup := ENNReal.toReal_mono ENNReal.ofReal_ne_top (exponential_upper (M:=M) hr hu)
    rw [mul_assoc, ENNReal.toReal_ofReal (mul_nonneg (exp_nonneg _) hb.le)] at hup
    exact ⟨(one_le_div hb).mpr hlo,(div_le_iff₀ hb).mpr hup⟩
  have he : Tendsto (fun r : ℝ => exp (2*r*M)) (𝓝[>] 0) (𝓝 1) := by
    have h : Continuous (fun r : ℝ => exp (2*r*M)) := by fun_prop
    simpa using h.continuousAt.continuousWithinAt.tendsto (x:=0) (s:=Ioi 0)
  have hrpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (hrpos.mono fun r hr => (bounds r hr).1)
    (hrpos.mono fun r hr => (bounds r hr).2)

/-- At any fixed positive shift the leading large-depth moment is `(M/r)^u`. -/
theorem shifted_lapse_large_depth {M u : ℝ} (hM : 0 < M) (hu : 0 < u) :
    Tendsto (fun r : ℝ => (inverseMoment (oqedHeatMeasure (2*r) M) u).toReal /
      (M/r)^u) atTop (𝓝 1) := by
  have hz : Tendsto (fun r : ℝ => 2*r*M) atTop atTop := by
    convert (tendsto_id.atTop_mul_const (mul_pos two_pos hM)) using 1
    ext r
    dsimp
    ring
  have h := (correction_limit u).comp hz
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ), h.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1))]
    with r hr hpos
  have hp := rpow_pos_of_pos (div_pos hM hr) u
  change 0 < correction u (2*r*M) at hpos
  rw [shifted_lapse_corrected hr hM hu, ENNReal.toReal_ofReal (mul_nonneg hp.le hpos.le)]
  change correction u (2*r*M) = _
  field_simp

end UV.RevisionJointHeat
