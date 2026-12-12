import UV.RigidFinish

/-!
# The rigid source on the spatial unit sphere × both polarizations × radius

In the polar L² coordinates used here the radial density is dr and the
source includes the Jacobian factor r. This keeps both polarizations and
all positive radii, including the zero-coupling case.
-/

noncomputable section
open MeasureTheory Set Filter Real
open scoped ENNReal RealInnerProductSpace Topology

namespace UV.RigidFinish

open UV.SectorPlane UV.ContinueRigidLaw UV.ContinueRigidThreshold

structure Polarization where
  basis : Direction → OrthonormalBasis (Fin 3) ℝ Spatial
  normal : ∀ n, basis n 0 = (n : Spatial)
  measurable : ∀ i : Fin 2, Measurable (fun n => basis n i.succ)

abbrev Channel := Direction × Fin 2
abbrev Mode := Channel × ℝ
abbrev channels : Measure Channel := solidAngle.prod Measure.count
abbrev radial : Measure ℝ := volume.restrict (Ioi 0)
abbrev modeMeasure : Measure Mode := channels.prod radial

def frequency (v : Spatial) (x : Mode) : ℝ := x.2 * doppler v x.1.1

theorem doppler_pos {v : Spatial} (hv : ‖v‖ < 1) (n : Direction) :
    0 < doppler v n := (sub_pos.mpr hv).trans_le (doppler_bounds v n).1

theorem doppler_measurable (v : Spatial) : Measurable (doppler v) :=
  measurable_const.sub ((continuous_const.inner continuous_id).measurable.comp measurable_subtype_coe)

theorem frequency_measurable (v : Spatial) : Measurable (frequency v) :=
  measurable_snd.mul ((doppler_measurable v).comp (measurable_fst.comp measurable_fst))

theorem positive_radius : ∀ᵐ x ∂modeMeasure, 0 < x.2 :=
  Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)

theorem frequency_pos {v : Spatial} (hv : ‖v‖ < 1) :
    ∀ᵐ x ∂modeMeasure, 0 < frequency v x :=
  positive_radius.mono fun _ hx => mul_pos hx (doppler_pos hv _)

namespace Polarization

variable (P : Polarization) (e : ℝ) {a : ℝ} {v : Spatial}

def amplitude (v : Spatial) (c : Channel) : ℝ :=
  -e * ⟪v, P.basis c.1 c.2.succ⟫ / √(2*(2*π)^3)

theorem amplitude_measurable (v : Spatial) : Measurable (P.amplitude e v) := by
  apply measurable_from_prod_countable_left
  intro i
  exact (measurable_const.mul ((continuous_const.inner continuous_id).measurable.comp
    (P.measurable i))).div_const _

theorem amplitude_sq (v : Spatial) (c : Channel) :
    P.amplitude e v c ^ 2 =
      e^2/(2*(2*π)^3) * ⟪v, P.basis c.1 c.2.succ⟫^2 := by
  rw [amplitude, div_pow, Real.sq_sqrt (by positivity)]
  ring

theorem amplitude_le (v : Spatial) (c : Channel) :
    P.amplitude e v c ^ 2 ≤ e^2/(2*(2*π)^3) * ‖v‖^2 := by
  rw [P.amplitude_sq]
  have h := abs_real_inner_le_norm v (P.basis c.1 c.2.succ)
  rw [(P.basis c.1).orthonormal.1 _, mul_one] at h
  exact mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_left₀ (abs_nonneg _) h 2)
    (by positivity)

theorem sum_sq (v : Spatial) (n : Direction) :
    (∑ i : Fin 2, P.amplitude e v (n,i) ^ 2) =
      e^2/(2*(2*π)^3) * (‖v‖ ^ 2 - ⟪v, (n : Spatial)⟫ ^ 2) := by
  have h := (P.basis n).sum_sq_inner_left v
  rw [Fin.sum_univ_succ, P.normal] at h
  simp_rw [P.amplitude_sq, ← Finset.mul_sum]
  congr 1
  linarith

def coupling (a : ℝ) (v : Spatial) (x : Mode) : ℝ :=
  P.amplitude e v x.1 * √x.2 * exp (-a*x.2)

/-- The factor r is absorbed by the polar L² isometry (d³k = r² dr dΩ). -/
theorem coupling_eq (a : ℝ) (v : Spatial) (x : Mode) (hr : 0 < x.2) :
    P.coupling e a v x =
      x.2 * (-e * ⟪v, P.basis x.1.1 x.1.2.succ⟫ / (√((2*π)^3) * √(2*x.2)) *
        exp (-a*x.2)) := by
  rw [coupling, amplitude, sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
    sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  field_simp
  rw [sq_sqrt hr.le]

theorem coupling_measurable (a : ℝ) (v : Spatial) : Measurable (P.coupling e a v) :=
  (((P.amplitude_measurable e v).comp measurable_fst).mul measurable_snd.sqrt).mul
    (measurable_snd.const_mul (-a)).exp

theorem coupling_sq (a : ℝ) (v : Spatial) (x : Mode) (hr : 0 < x.2) :
    P.coupling e a v x ^ 2 = P.amplitude e v x.1 ^ 2 * x.2 * exp (-(2*a)*x.2) := by
  rw [coupling, mul_pow, mul_pow, sq_sqrt hr.le, sq (exp _), ← Real.exp_add]
  ring_nf

theorem coupling_mem (ha : 0 < a) (v : Spatial) : MemLp (P.coupling e a v) 2 modeMeasure := by
  have hm := (P.coupling_measurable e a v).aestronglyMeasurable (μ := modeMeasure)
  rw [memLp_two_iff_integrable_sq hm]
  let K := e^2/(2*(2*π)^3) * ‖v‖^2
  have hI : Integrable (fun r => exp (-a*r)) radial :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0
  apply ((integrable_const (μ := channels) (K/a)).mul_prod hI).mono' (hm.pow 2)
  filter_upwards [positive_radius] with x hr
  have h : x.2 ≤ exp (a*x.2) / a :=
    (le_div_iff₀ ha).mpr (by linarith [Real.add_one_le_exp (a*x.2)])
  rw [Pi.pow_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), P.coupling_sq _ _ _ _ hr]
  calc
    _ ≤ (K * (exp (a*x.2) / a)) * exp (-(2*a)*x.2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul (P.amplitude_le e v x.1) h hr.le
        (by unfold K; positivity)) (exp_pos _).le
    _ = _ := by rw [mul_assoc, div_mul_eq_mul_div, ← exp_add]; ring_nf

theorem shift_integrable (ha : 0 < a) (hv : ‖v‖ < 1) :
    Integrable (fun x => P.coupling e a v x ^ 2 / frequency v x) modeMeasure := by
  have hI : Integrable (fun r => exp (-(2*a)*r)) radial :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  let K := e^2/(2*(2*π)^3) * ‖v‖^2
  apply ((integrable_const (μ := channels) (K/(1-‖v‖))).mul_prod hI).mono'
    (((P.coupling_measurable e a v).pow_const 2).div (frequency_measurable v)).aestronglyMeasurable
  filter_upwards [positive_radius] with x hr
  have hd := doppler_pos hv x.1.1
  rw [Real.norm_eq_abs, P.coupling_sq _ _ _ _ hr, frequency, abs_of_nonneg (by positivity)]
  calc
    _ = P.amplitude e v x.1 ^ 2 / doppler v x.1.1 * exp (-(2*a)*x.2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (div_le_div₀ (by positivity) (P.amplitude_le e v x.1)
        (sub_pos.mpr hv) (doppler_bounds v _).1) (exp_pos _).le

def modes (ha : 0 < a) (hv : ‖v‖ < 1) : Modes modeMeasure where
  ω := frequency v
  g := P.coupling e a v
  measurable := frequency_measurable v
  pos := frequency_pos hv
  source := P.coupling_mem e ha v
  shift := P.shift_integrable e ha hv

theorem radial_rate (ha : 0 < a) (hv : ‖v‖ < 1) {t : ℝ} (ht : 0 ≤ t) (c : Channel) :
    (∫ r, P.coupling e a v (c,r) ^ 2 / frequency v (c,r) *
      exp (-(t * frequency v (c,r))) ∂radial) =
      P.amplitude e v c ^ 2 / doppler v c.1 / (2*a+t*doppler v c.1) := by
  have hd := doppler_pos hv c.1
  have hp : 0 < 2*a+t*doppler v c.1 := by positivity
  calc
    _ = ∫ r in Ioi (0:ℝ), P.amplitude e v c ^ 2 / doppler v c.1 *
        exp (-(2*a+t*doppler v c.1)*r) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      dsimp only
      rw [P.coupling_sq e a v (c,r) hr, frequency]
      change P.amplitude e v c ^ 2 * r * exp (-(2*a)*r) / (r*doppler v c.1) *
        exp (-(t*(r*doppler v c.1))) = _
      have h : 0 < r := hr
      rw [div_mul_eq_mul_div, mul_assoc, ← exp_add]
      have hh : -(2*a)*r + -(t*(r*doppler v c.1)) = -(2*a+t*doppler v c.1)*r := by ring
      rw [hh]
      field_simp
    _ = _ := by
      rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hp), mul_zero, exp_zero]
      rw [div_neg]; ring

theorem rate_eq (ha : 0 < a) (hv : ‖v‖ < 1) {t : ℝ} (ht : 0 ≤ t) :
    (P.modes e ha hv).rate t =
      ∫ n, doppler v n / (2*a+t*doppler v n) ∂angularMeasure e v := by
  let m := P.modes e ha hv
  let f := fun x => m.g x ^ 2 / m.ω x * exp (-(t*m.ω x))
  have hi : Integrable f modeMeasure := by
    apply m.shift.mono' (m.shift.aestronglyMeasurable.mul
      (m.measurable.const_mul t).neg.exp.aestronglyMeasurable)
    filter_upwards [m.pos] with x hx
    change ‖m.g x ^ 2 / m.ω x * exp (-(t*m.ω x))‖ ≤ m.g x ^ 2 / m.ω x
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (by simp; positivity))
  change (∫ x, f x ∂modeMeasure) = _
  rw [integral_prod f hi, integral_prod _ hi.integral_prod_left, integral_angularMeasure]
  apply integral_congr_ae
  apply ae_of_all
  intro n
  dsimp only
  rw [integral_count]
  change (∑ i : Fin 2, ∫ r, P.coupling e a v ((n,i),r) ^ 2 / frequency v ((n,i),r) *
    exp (-(t * frequency v ((n,i),r))) ∂radial) = _
  simp_rw [P.radial_rate e ha hv ht]
  have hd := doppler_pos hv n
  rw [← Finset.sum_div, ← Finset.sum_div, P.sum_sq, angularWeight]
  field_simp

theorem threshold (core : ℝ) (ha : 0 < a) (hv : ‖v‖ < 1) :
    core + e^2/(8*π^2*a) - (P.modes e ha hv).energy = rigidThreshold core e a ‖v‖ := by
  rw [← Modes.rate_zero, P.rate_eq e ha hv le_rfl, integral_angularMeasure]
  let c := e^2/(2*(2*π)^3) / (2*a)
  have hm : Integrable (fun n => angularWeight e v n * (doppler v n / (2*a+0*doppler v n)))
      solidAngle := by
    haveI : CompactSpace Direction := by
      apply isCompact_iff_compactSpace.mp
      convert isCompact_sphere (0 : Spatial) 1 using 1
      ext x
      exact mem_sphere_zero_iff_norm.symm
    have hd : Continuous (doppler v) := continuous_const.sub
      (continuous_const.inner continuous_subtype_val)
    have hc := (continuous_angularWeight e hv).mul (hd.div_const (2*a))
    simpa using hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have heq : e^2/(8*π^2*a) = ∫ _ : Direction, c ∂solidAngle := by
    rw [integral_const, smul_eq_mul, measureReal_def, solidAngle_mass,
      ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ 4*π)]
    unfold c
    field_simp [pi_ne_zero]
    ring
  rw [add_sub_assoc, heq, ← integral_sub (integrable_const _) hm]
  have hpoint (n : Direction) :
      c - angularWeight e v n * (doppler v n / (2*a+0*doppler v n)) =
      c * angularEnergyFactor v n := by
    have hd := doppler_pos hv n
    unfold c angularWeight angularEnergyFactor
    simp only [zero_mul, add_zero]
    field_simp [pi_ne_zero]
  rw [integral_congr_ae (ae_of_all _ hpoint), integral_const_mul, rigidThreshold]
  have hfactor := (div_eq_iff (by positivity : (4*π:ℝ) ≠ 0)).mp (angular_energy_factor_closed hv)
  rw [hfactor]
  unfold c
  field_simp [pi_ne_zero]
  ring

def exponent (a : ℝ) (v : Spatial) (t : ℝ) : ℝ :=
  ∫ n, log (1+t*doppler v n/(2*a)) ∂angularMeasure e v

theorem exponent_deriv (ha : 0 < a) (hv : ‖v‖ < 1) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (exponent e a v) ((P.modes e ha hv).rate t) t := by
  haveI := finite_angularMeasure e hv
  rw [P.rate_eq e ha hv ht]
  let f := fun s n => log (1 + s*doppler v n/(2*a))
  let df := fun s n => doppler v n / (2*a+s*doppler v n)
  have hm (s : ℝ) : Measurable (f s) :=
    (measurable_const.add (((doppler_measurable v).const_mul s).div_const _)).log
  have hi : Integrable (f t) (angularMeasure e v) := by
    apply (integrable_const (t*(1+‖v‖)/(2*a))).mono' (hm t).aestronglyMeasurable
    apply ae_of_all
    intro n
    have hd := doppler_pos hv n
    have h₁ : 0 ≤ t*doppler v n/(2*a) := by positivity
    unfold f
    rw [Real.norm_eq_abs, abs_of_nonneg (log_nonneg (le_add_of_nonneg_right h₁))]
    refine (log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [add_comm, add_sub_cancel_right]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (doppler_bounds v n).2 ht)
      (by positivity)
  have hden (s : ℝ) (hs : s ∈ Metric.ball t (a/(1+‖v‖))) (n : Direction) :
      a ≤ 2*a+s*doppler v n := by
    have hu := (doppler_bounds v n).2
    have hd := doppler_pos hv n
    rw [Metric.mem_ball, Real.dist_eq] at hs
    have h₁ := (abs_lt.mp hs).1
    have h₂ := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ a/(1+‖v‖))
    rw [div_mul_cancel₀ _ (by positivity)] at h₂
    linarith [mul_nonneg ht hd.le, mul_lt_mul_of_pos_right h₁ hd]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := f) (F' := df) (μ := angularMeasure e v)
    (bound := fun _ => (1+‖v‖)/a) (by positivity : 0 < a/(1+‖v‖))
    (Eventually.of_forall fun s => (hm s).aestronglyMeasurable) hi
    ((doppler_measurable v).div (measurable_const.add
      ((doppler_measurable v).const_mul t))).aestronglyMeasurable ?_ (integrable_const _) ?_).2
  · apply ae_of_all
    intro n s hs
    have hd := doppler_pos hv n
    have hp := ha.trans_le (hden s hs n)
    dsimp only [df]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_div₀ (by positivity) (doppler_bounds v n).2 ha (hden s hs n)
  · apply ae_of_all
    intro n s hs
    have hp := ha.trans_le (hden s hs n)
    have hn : 0 < 1 + s*doppler v n/(2*a) := by
      rw [← div_self (by positivity : (2*a:ℝ) ≠ 0), ← add_div]
      positivity
    convert ((((hasDerivAt_id' s).mul_const (doppler v n)).div_const (2*a)).const_add 1).log
      hn.ne' using 1
    unfold df
    field_simp

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The exact shifted vacuum matrix element, now derived from the unshifted
charged Hamiltonian in the transverse basis. -/
theorem vacuum_laplace {ha : 0 < a} {hv : ‖v‖ < 1} {core : ℝ}
    {A : Charged (P.modes e ha hv) (core + e^2/(8*π^2*a)) F} (T : Evolution A)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    ⟪T.state τ, A.E 0⟫ =
      exp (-(∫ n, angularWeight e v n * log (1+τ*doppler v n/(2*a)) ∂solidAngle)) := by
  rw [T.vacuum (D := exponent e a v) (by simp [exponent])
    (fun _ ht => (P.exponent_deriv e ha hv ht).continuousAt.continuousWithinAt)
    (fun _ ht => P.exponent_deriv e ha hv ht.le) hτ, exponent, integral_angularMeasure]

/-- Variational threshold for the charged Hamiltonian in physical variables. -/
theorem positive_bottom {ha : 0 < a} {hv : ‖v‖ < 1} {core : ℝ} (hc : 0 < core)
    {A : Charged (P.modes e ha hv) (core + e^2/(8*π^2*a)) F} (hf : A.HasBoseForm) :
    IsGLB A.rayleigh (rigidThreshold core e a ‖v‖) ∧ 0 < rigidThreshold core e a ‖v‖ := by
  refine ⟨?_, rigidThreshold_pos _ _ _ _ hc ha (norm_nonneg _) hv⟩
  rw [← P.threshold e core ha hv]
  exact A.bottom hf

theorem laplace_moving {ha : 0 < a} {hv : ‖v‖ < 1} {core : ℝ}
    {A : Charged (P.modes e ha hv) (core + e^2/(8*π^2*a)) F} (T : Evolution A)
    (he : e ≠ 0) (hm : v ≠ 0) {τ : ℝ} (hτ : 0 ≤ τ) :
    laplaceTransform (emittedEnergyLaw (dopplerRateMeasure (angularMeasure e v) a v)
      (2*a/(1-‖v‖))) τ = ENNReal.ofReal ⟪T.state τ, A.E 0⟫ := by
  rw [P.vacuum_laplace e T hτ, laplaceTransform_angularLaw e ha hv _ hτ]
  rw [angularMeasure_mass]
  exact angularWeight_integral_pos e hv he hm

theorem laplace_rest {ha : 0 < a} {hv : ‖v‖ < 1} {core : ℝ}
    {A : Charged (P.modes e ha hv) (core + e^2/(8*π^2*a)) F} (T : Evolution A)
    (h : e = 0 ∨ v = 0) {τ : ℝ} (hτ : 0 ≤ τ) :
    ⟪T.state τ, A.E 0⟫ = 1 := by
  rw [P.vacuum_laplace e T hτ, ← integral_angularMeasure, angularMeasure_eq_zero h]
  simp

end Polarization
end UV.RigidFinish
