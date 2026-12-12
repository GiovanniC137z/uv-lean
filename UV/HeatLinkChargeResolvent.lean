import UV.HeatLinkFixedProbes

/-! Continuity in the electric charge of all finite inverse minors.
For fixed inverse input we need only strong continuity of the hopping
operator. The uniform mass bound then controls the resolvent identity. -/
noncomputable section
open MeasureTheory Real Filter UV.SectorPlane
open scoped ENNReal ComplexInnerProductSpace Topology
namespace UV.HeatLinkMarks

theorem strong_kernel {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (K : ℝ → SlabKernel.Bounded X) (B : ℝ) (hb : ∀ e x y, ‖(K e).val x y‖ ≤ B)
    (hc : ∀ x y, Continuous (fun e => (K e).val x y)) (v : Lp ℂ 2 μ) :
    Continuous (fun e => SlabKernel.operator μ (K e) v) := by
  let F := fun e x => ∫ y, (K e).val x y * v y ∂μ
  let V := ∫ y, B * ‖v y‖ ∂μ
  have hi := ((Lp.memLp v).integrable (by norm_num : (1:ℝ≥0∞)≤2)).norm.const_mul B
  have hf (e x) : Measurable (fun y => (K e).val x y*v y) :=
    ((K e).measurable.comp measurable_prodMk_left).mul (Lp.stronglyMeasurable v).measurable
  have hd (e x y) : ‖(K e).val x y*v y‖ ≤ B*‖v y‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb e x y) (norm_nonneg _)
  have hm (e) : Measurable (F e) :=
    ((K e).measurable.mul ((Lp.stronglyMeasurable v).measurable.comp
      measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  have hcont (x) : Continuous (fun e => F e x) :=
    continuous_of_dominated (fun e => (hf e x).aestronglyMeasurable)
      (fun e => ae_of_all _ (hd e x)) hi (ae_of_all _ fun y => (hc x y).mul continuous_const)
  have hfV (e x) : ‖F e x‖ ≤ V :=
    (norm_integral_le_integral_norm _).trans (integral_mono
      (hi.mono' (hf e x).aestronglyMeasurable (ae_of_all _ (hd e x))).norm hi (hd e x))
  let T := fun e => SlabKernel.operator μ (K e) v
  apply continuous_iff_continuousAt.mpr
  intro b
  have hg (e) : ‖T e - T b‖^2 = ∫ x, ‖F e x - F b x‖^2 ∂μ := by
    have h := congrArg RCLike.re (L2.inner_def (𝕜 := ℂ) (T e-T b) (T e-T b))
    rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) _ _)] at h
    simp only [←norm_sq_eq_re_inner] at h
    rw [h]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (T e) (T b),SlabKernel.operator_coe μ (K e) v,
      SlabKernel.operator_coe μ (K b) v] with x hx he hb'
    rw [hx,Pi.sub_apply]
    simp only [T,he,hb',F]
  have hs : Continuous (fun e => ‖T e-T b‖^2) := by
    simp_rw [hg]
    apply continuous_of_dominated (bound:=fun _ => (V+V)^2)
      (fun e => (((hm e).sub (hm b)).norm.pow_const 2).aestronglyMeasurable)
      _ (integrable_const _) (ae_of_all _ fun x => ((hcont x).sub continuous_const).norm.pow 2)
    intro e
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add (hfV e x) (hfV b x))) 2
  change Tendsto T (𝓝 b) (𝓝 (T b))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [sqrt_sq (norm_nonneg _),sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),sqrt_zero] using (hs.sqrt.tendsto b)

variable {b : NormalReciprocalBasis} {a m : ℝ} (ha : 0<a) (hm : 0<m)
  {A : OSFourSpace → OSFourSpace} (hA : Continuous A) (hper : LatticePeriodic b A)

theorem inverse_charge_continuous (w : SpinSpace b) :
    Continuous (fun e => massiveInverse hm (full_skew ha e hA hper) w) := by
  let T := fun e => fullHop b ha e hA
  let R := fun e => massiveInverse hm (full_skew ha e hA hper)
  have ht (v : SpinSpace b) : Continuous (fun e => T e v) :=
    strong_kernel (spinVolume b) (fun e => fullKernel b ha e hA) (endpoint_entry_bound b ha).choose
      (fun e x y => (fullKernel b ha e hA).bounded x y)
      (fun x y => endpoint_charge_continuous b ha A x.1 y.1 x.2 y.2) v
  apply continuous_iff_continuousAt.mpr
  intro c
  let v := R c w
  change Tendsto (fun e => R e w) (𝓝 c) (𝓝 v)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hd (e) : R e w-v = R e (T c v-T e v) := by
    have h : w - massShift m (T e) v = T c v-T e v := by
      calc
        _ = massShift m (T c) v - massShift m (T e) v :=
          congrArg (fun z => z - massShift m (T e) v) (inverse_identities hm (full_skew ha c hA hper) w).2.symm
        _ = _ := by simp [massShift]
    rw [←h,map_sub]
    exact congrArg (fun z => R e w-z) (inverse_identities hm (full_skew ha e hA hper) v).1.symm
  have h : Continuous (fun e => m⁻¹ * ‖T c v - T e v‖) :=
    continuous_const.mul ((continuous_const (y:=T c v)).sub (ht v)).norm
  apply squeeze_zero (fun e => norm_nonneg _) _ (by simpa using h.tendsto c :
    Tendsto (fun e => m⁻¹ * ‖T c v - T e v‖) (𝓝 c) (𝓝 0))
  intro e
  rw [hd e]
  exact ((R e).le_opNorm _).trans (mul_le_mul_of_nonneg_right (inverse_bound hm _) (norm_nonneg _))

theorem open_minor_continuous {n : ℕ} (v w : Fin n → SpinSpace b) :
    Continuous (fun e => openMinor ha hm e hA hper v w) := by
  apply Continuous.matrix_det
  exact continuous_pi fun i => continuous_pi fun j =>
    continuous_const.inner (inverse_charge_continuous ha hm hA hper (w j))

end UV.HeatLinkMarks
