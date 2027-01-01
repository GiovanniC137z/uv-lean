import UV.LightFrontCommutator
import UV.LocalFinishScalar
import UV.SmoothReflection

/-! Boundary consequence of weak exterior harmonicity. For the radial mean
J, write u(r) = r J(r). Radial testing of exterior harmonicity gives the
weak equation ∫ φ' u' = 0 on r > |t|. The Maxwell argument producing
this weak equation from spacelike commutativity is a separate step. -/

noncomputable section
namespace UV.PortLightFront
open MeasureTheory Set Filter Real UV.SectorPlane
open scoped Topology ContDiff Convolution

def ExteriorWeak (a : ℝ) (v : ℝ → ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
    (∫ r, deriv φ r * v r) = 0

theorem ExteriorWeak.constant {a : ℝ} {v : ℝ → ℝ} (hw : ExteriorWeak a v)
    (hc : Continuous v) {x y : ℝ} (hx : a < x) (hy : a < y) : v x = v y := by
  let L := ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)
  let f := fun n => timeProbeKernel n ⋆[L,volume] v
  have h (n : ℕ) (z : ℝ) (hz : a + timeProbeRadius n < z) :
      HasDerivAt (f n) 0 z := by
    have h1 : ContDiff ℝ 1 (timeProbeKernel n) := (timeProbeBump n).contDiff_normed
    have p := HasCompactSupport.hasDerivAt_convolution_left L
      (show HasCompactSupport (timeProbeKernel n) from (timeProbeBump n).hasCompactSupport_normed)
      h1 (hc.locallyIntegrable (μ := volume)) z
    have hs : tsupport (smoothTimeProbe n z) ⊆ Ioi a := by
      have s := closure_minimal (smoothTimeProbe_support_subset n z) Metric.isClosed_closedBall
      intro r hr
      have he := Metric.mem_closedBall.mp (s hr)
      rw [Real.dist_eq] at he
      change a < r
      linarith [(abs_le.mp he).1]
    have w := hw _ (smoothTimeProbe_contDiff n z) (smoothTimeProbe_hasCompactSupport n z) hs
    have e : (deriv (timeProbeKernel n) ⋆[L,volume] v) z = 0 := by
      rw [convolution, ← integral_sub_left_eq_self _ volume z]
      have der (r : ℝ) : deriv (smoothTimeProbe n z) r = -deriv (timeProbeKernel n) (z-r) := by
        have q := (((h1.differentiable le_rfl) (z-r)).hasDerivAt.comp r
          ((hasDerivAt_id' r).const_sub z)).deriv
        simpa only [mul_neg, mul_one] using q
      simp only [der, neg_mul, integral_neg, neg_eq_zero] at w
      simpa only [L,ContinuousLinearMap.lsmul_apply, smul_eq_mul,sub_sub_cancel] using w
    rw [e] at p
    exact p
  have ht (z : ℝ) : Tendsto (fun n => f n z) atTop (𝓝 (v z)) :=
    ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume)
      (φ := timeProbeBump) timeProbeRadius_tendsto hc z
  apply tendsto_nhds_unique ((ht x).congr' ?_) (ht y)
  filter_upwards [timeProbeRadius_tendsto.eventually
    (gt_mem_nhds (sub_pos.mpr (lt_min hx hy)))] with n hn
  have q := h n
  change timeProbeRadius n < min x y - a at hn
  exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun z hz => (q z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (q z hz).deriv)
    (show a + timeProbeRadius n < x by linarith [min_le_left x y])
    (show a + timeProbeRadius n < y by linarith [min_le_right x y])

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {freq : Ω → ℝ} {k : Ω → Spatial}

theorem spherical_decay (hfreq : Measurable freq) (hk : Measurable k)
    (hn : ∀ᵐ w ∂μ, k w ≠ 0) (t : ℝ) :
    Tendsto (spherical μ freq k t) atTop (𝓝 0) := by
  have eq (r : ℝ) : spherical μ freq k t r =
      ∫ w, 2*sin (freq w*t)*sinc (r*‖k w‖) ∂μ := by
    rw [spherical_eq μ hfreq hk,mean]
    simp_rw [angular_wave]
  rw [funext eq]
  have z : (0 : ℝ) = ∫ _ : Ω, (0 : ℝ) ∂μ := by simp
  rw [z]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 2)
    (.of_forall fun r => ?_) (.of_forall fun r => .of_forall fun w => ?_)
    (integrable_const _) ?_
  · exact ((measurable_const.mul (continuous_sin.measurable.comp (hfreq.mul_const t))).mul
      (continuous_sinc.measurable.comp (measurable_const.mul hk.norm))).aestronglyMeasurable
  · simp only [Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (mul_le_of_le_one_right (by positivity) (abs_sinc_le_one _)).trans
      (mul_le_of_le_one_right (by norm_num) (abs_sin_le_one _))
  filter_upwards [hn] with w hw
  have hp := norm_pos_iff.mpr hw
  have h : Tendsto (fun r => sinc (r*‖k w‖)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_id.atTop_mul_const hp).const_div_atTop 1)
    filter_upwards [eventually_gt_atTop 0] with r hr
    have m := mul_pos hr hp
    rw [Real.norm_eq_abs,sinc_of_ne_zero m.ne',abs_div,abs_of_pos m]
    exact div_le_div_of_nonneg_right (abs_sin_le_one _) m.le
  simpa only [mul_zero] using h.const_mul (2*sin (freq w*t))

/-- The exterior equation only involves smooth tests strictly outside
the light cone. Its boundary value follows by continuity at finite mass. -/
theorem exterior_front (hfreq : Measurable freq) (hk : Measurable k)
    (hn : ∀ᵐ w ∂μ, k w ≠ 0) (t : ℝ)
    (hw : ExteriorWeak |t| (deriv (fun r => r*spherical μ freq k t r))) :
    (∫ w, sin (t*(freq w+‖k w‖))+sin (t*(freq w-‖k w‖)) ∂μ) = 0 := by
  let v (r : ℝ) := 2*∫ w, sin (freq w*t)*cos (r*‖k w‖) ∂μ
  have hc : Continuous v := by
    unfold v
    apply continuous_const.mul
    apply continuous_iff_continuousAt.mpr
    intro r
    apply continuousAt_of_dominated (bound := fun _ => 1)
    · exact .of_forall fun a => ((continuous_sin.measurable.comp (hfreq.mul_const t)).mul
        (continuous_cos.measurable.comp (measurable_const.mul hk.norm))).aestronglyMeasurable
    · refine .of_forall fun a => .of_forall fun w => ?_
      rw [Real.norm_eq_abs,abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (abs_sin_le_one _)
    · exact integrable_const _
    · exact .of_forall fun w => by fun_prop
  have h (r : ℝ) : HasDerivAt (fun z => z*spherical μ freq k t z) (v r) r :=
    wave_derivative μ hfreq hk t r
  rw [show deriv (fun r => r*spherical μ freq k t r) = v from funext fun z => (h z).deriv] at hw
  let a := v (|t|+1)
  have flat (r : ℝ) (hr : |t| < r) : v r = a :=
    hw.constant hc hr (by linarith)
  obtain ⟨c,he⟩ := isOpen_Ioi.exists_eq_add_of_deriv_eq (f := fun z => z*spherical μ freq k t z)
    (g := fun z => z*a) (s := Ioi |t|) isPreconnected_Ioi
    (fun z _ => (h z).differentiableAt.differentiableWithinAt)
    (by fun_prop) (fun z hz => by rw [(h z).deriv,flat z hz]; simp)
  have ha : a = 0 := by
    have hl : Tendsto (spherical μ freq k t) atTop (𝓝 a) := by
      have h' : Tendsto (fun z : ℝ => a+c/z) atTop (𝓝 a) := by
        simpa using (tendsto_const_nhds (x:=a)).add (tendsto_id.const_div_atTop c)
      refine h'.congr' ?_
      filter_upwards [eventually_gt_atTop |t|] with r hr
      have e : r*spherical μ freq k t r = r*a+c := he hr
      have p := (abs_nonneg t).trans_lt hr
      field_simp
      linarith
    exact tendsto_nhds_unique hl (spherical_decay μ hfreq hk hn t)
  have vb : v |t| = 0 := by
    apply tendsto_nhds_unique (hc.continuousWithinAt (s:=Ioi |t|) (x:=|t|)).tendsto
    exact tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun r hr =>
      ((flat r hr).trans ha).symm)
  apply UV.LocalLaws.front_identity μ freq (fun w => ‖k w‖) t
  rcases le_total 0 t with ht|ht
  · simpa only [v,abs_of_nonneg ht] using vb
  · simpa only [v,abs_of_nonpos ht,neg_mul,cos_neg] using vb

end UV.PortLightFront
