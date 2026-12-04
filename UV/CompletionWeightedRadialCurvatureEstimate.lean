import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic
import Lean.Util.CollectAxioms

/-! Finite curvature action gives the actual cubic profile estimate.

The weighted Cauchy--Schwarz estimate is proved here, not assumed.
`CurvatureIntegralData` records the local integral characterization of the
absolutely continuous first derivative. The adapter from Mathlib's literal
`AbsolutelyContinuousOnInterval` to that characterization is a separate,
still missing gate. Thus this file alone does not verify the full manuscript
regularity class. All statements are uncompiled drafts until their original
source and transitive-axiom gate have passed.
-/

noncomputable section
open MeasureTheory Set Filter Real
open scoped InnerProductSpace Topology

namespace UV.WeightedRadialCurvature

private theorem integral_product_square_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {a b : X → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    (∫ x, a x * b x ∂μ) ^ 2 ≤
      (∫ x, a x ^ 2 ∂μ) * (∫ x, b x ^ 2 ∂μ) := by
  have hi (u v : X → ℝ) (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
      ⟪hu.toLp u, hv.toLp v⟫_ℝ = ∫ x, u x * v x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hx hy
    rw [hx, hy]
    simp [RCLike.inner_apply, mul_comm]
  have h := real_inner_mul_inner_self_le (ha.toLp a) (hb.toLp b)
  rw [hi a b ha hb, hi a a ha ha, hi b b hb hb] at h
  simpa only [pow_two] using h

/-- Finite weighted action and finite profile mass already make the
acceleration integrable. Both integrability and the squared Cauchy--Schwarz
bound are derived from the two genuine L2 factors. -/
theorem weighted_curvature_cauchy {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f h : X → ℝ} (hf : Integrable f μ)
    (hh : AEStronglyMeasurable h μ) (hpos : ∀ᵐ x ∂μ, 0 < f x)
    (hE : Integrable (fun x => h x ^ 2 / f x) μ) :
    Integrable h μ ∧ (∫ x, h x ∂μ) ^ 2 ≤
      (∫ x, h x ^ 2 / f x ∂μ) * (∫ x, f x ∂μ) := by
  let u : X → ℝ := fun x => h x / sqrt (f x)
  let v : X → ℝ := fun x => sqrt (f x)
  have huM : AEStronglyMeasurable u μ :=
    (hh.aemeasurable.div hf.aestronglyMeasurable.aemeasurable.sqrt).aestronglyMeasurable
  have hvM : AEStronglyMeasurable v μ :=
    hf.aestronglyMeasurable.aemeasurable.sqrt.aestronglyMeasurable
  have huSq : (fun x => u x ^ 2) =ᵐ[μ] (fun x => h x ^ 2 / f x) := by
    filter_upwards [hpos] with x hx
    simp only [u, div_pow, sq_sqrt hx.le]
  have hvSq : (fun x => v x ^ 2) =ᵐ[μ] f := by
    filter_upwards [hpos] with x hx
    exact sq_sqrt hx.le
  have hu : MemLp u 2 μ :=
    (memLp_two_iff_integrable_sq huM).mpr (hE.congr huSq.symm)
  have hv : MemLp v 2 μ :=
    (memLp_two_iff_integrable_sq hvM).mpr (hf.congr hvSq.symm)
  have huv : (fun x => u x * v x) =ᵐ[μ] h := by
    filter_upwards [hpos] with x hx
    exact div_mul_cancel₀ (h x) (sqrt_pos.mpr hx).ne'
  have hi : Integrable h μ := (hu.integrable_mul hv).congr huv
  refine ⟨hi, ?_⟩
  have hc := integral_product_square_le hu hv
  rwa [integral_congr_ae huv, integral_congr_ae huSq,
    integral_congr_ae hvSq] at hc

/-- A local primitive identity extends to the singular endpoint once
integrability is proved and the original first derivative is continuous.
The local identity is only needed strictly inside the unit interval. -/
theorem primitive_from_local_identity (g h : ℝ → ℝ)
    (hg : ContinuousOn g (Icc (0 : ℝ) 1)) (hg0 : g 0 = 0)
    (hh : IntegrableOn h (Icc (0 : ℝ) 1))
    (hlocal : ∀ a b : ℝ, 0 < a → a ≤ b → b < 1 →
      (∫ r in a..b, h r) = g b - g a) :
    ∀ r ∈ Icc (0 : ℝ) 1, (∫ s in (0 : ℝ)..r, h s) = g r := by
  let P : ℝ → ℝ := fun r => ∫ s in (0 : ℝ)..r, h s
  let q : ℝ → ℝ := fun r => g r - P r
  have hP : ContinuousOn P (Icc (0 : ℝ) 1) := by
    simpa only [P, uIcc_of_le zero_le_one] using intervalIntegral.continuousOn_primitive_interval
      (a := (0 : ℝ)) (b := 1) (by simpa only [uIcc_of_le zero_le_one] using hh)
  have hq : ContinuousOn q (Icc (0 : ℝ) 1) := hg.sub hP
  have hInt (a b : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
      IntervalIntegrable h volume a b := by
    apply (intervalIntegrable_iff' (by finiteness)).mpr
    apply hh.mono_set
    intro r hr
    exact ⟨(le_min ha.1 hb.1).trans hr.1, hr.2.trans (max_le ha.2 hb.2)⟩
  have hqLe (a b : ℝ) (ha : a ∈ Ioo (0 : ℝ) 1)
      (hb : b ∈ Ioo (0 : ℝ) 1) (hab : a ≤ b) : q a = q b := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hInt 0 a ⟨le_rfl, zero_le_one⟩ ⟨ha.1.le, ha.2.le⟩)
      (hInt a b ⟨ha.1.le, ha.2.le⟩ ⟨hb.1.le, hb.2.le⟩)
    have hdiff := hlocal a b ha.1 hab hb.2
    dsimp only [q, P]
    linarith
  have heq : EqOn q (fun _ => q (1 / 2)) (Ioo (0 : ℝ) 1) := by
    intro r hr
    have hc : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    rcases le_total r (1 / 2) with hrc | hcr
    · exact hqLe r (1 / 2) hr hc hrc
    · exact (hqLe (1 / 2) r hc hr hcr).symm
  have hall := heq.of_subset_closure hq continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)])
  intro r hr
  have he := (hall hr).trans (hall (x := 0) ⟨le_rfl, zero_le_one⟩).symm
  simp only [q, P, hg0, intervalIntegral.integral_same, sub_zero] at he
  linarith

/-- Exact action on an initial radial segment; the endpoints are
null sets, so this is the source's ordinary Lebesgue integral. -/
def curvatureAction (f h : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ s in Icc (0 : ℝ) r, h s ^ 2 / f s

/-- Calculus hypotheses preceding the estimate. The last field is the
local integral characterization of absolute continuity, not an assumed
derivative bound. Its adapter from Mathlib's AC definition remains open. -/
structure CurvatureIntegralData (f g h : ℝ → ℝ) : Prop where
  profile_continuous : ContinuousOn f (Icc (0 : ℝ) 1)
  slope_continuous : ContinuousOn g (Icc (0 : ℝ) 1)
  profile_zero : f 0 = 0
  slope_zero : g 0 = 0
  profile_derivative : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt f (g r) r
  acceleration_measurable : Measurable h
  profile_positive : ∀ r ∈ Ioc (0 : ℝ) 1, 0 < f r
  action_integrable : IntegrableOn (fun r => h r ^ 2 / f r) (Icc (0 : ℝ) 1)
  local_acceleration_primitive : ∀ a b : ℝ, 0 < a → a ≤ b → b < 1 →
    (∫ r in a..b, h r) = g b - g a

variable {f g h : ℝ → ℝ} (D : CurvatureIntegralData f g h)
include D

theorem profile_nonnegative {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : 0 ≤ f r := by
  rcases hr.1.eq_or_lt with hr0 | hr0
  · simp [← hr0, D.profile_zero]
  · exact (D.profile_positive r ⟨hr0, hr.2⟩).le

theorem profile_positive_ae {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) r), 0 < f s := by
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [(countable_singleton (0 : ℝ)).ae_notMem (volume : Measure ℝ)] with s hs hsr
  have hs0 : s ≠ 0 := hs
  exact D.profile_positive s ⟨lt_of_le_of_ne hsr.1 hs0.symm, hsr.2.trans hr.2⟩

theorem acceleration_integrable : IntegrableOn h (Icc (0 : ℝ) 1) :=
  (weighted_curvature_cauchy D.profile_continuous.integrableOn_Icc
    D.acceleration_measurable.aestronglyMeasurable
    ((profile_positive_ae D) ⟨zero_le_one, le_rfl⟩) D.action_integrable).1

theorem slope_primitive {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    (∫ s in (0 : ℝ)..r, h s) = g r :=
  primitive_from_local_identity g h D.slope_continuous D.slope_zero
    (acceleration_integrable D) D.local_acceleration_primitive r hr

theorem profile_primitive {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    (∫ s in (0 : ℝ)..r, g s) = f r := by
  have hi : IntervalIntegrable g volume 0 r := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hr.1]
    exact D.slope_continuous.mono (Icc_subset_Icc le_rfl hr.2)
  simpa only [D.profile_zero, sub_zero] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1
      (D.profile_continuous.mono (Icc_subset_Icc le_rfl hr.2))
      (fun s hs => D.profile_derivative s ⟨hs.1, hs.2.trans_le hr.2⟩) hi

theorem curvatureAction_nonnegative {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    0 ≤ curvatureAction f h r := by
  apply integral_nonneg_of_ae
  filter_upwards [(profile_positive_ae D) hr] with s hs
  exact div_nonneg (sq_nonneg _) hs.le

theorem curvatureAction_mono {r s : ℝ} (_hr : r ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) (hrs : r ≤ s) :
    curvatureAction f h r ≤ curvatureAction f h s := by
  apply setIntegral_mono_set
    (D.action_integrable.mono_set (Icc_subset_Icc le_rfl hs.2))
  · filter_upwards [(profile_positive_ae D) hs] with x hx
    exact div_nonneg (sq_nonneg _) hx.le
  · exact Filter.Eventually.of_forall (fun x hx => ⟨hx.1, hx.2.trans hrs⟩)

/-- The first derivative estimate is obtained from the weighted action
and the proved integral identity. -/
theorem slope_square_le_action_mass {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    (g r) ^ 2 ≤ curvatureAction f h r * (∫ s in Icc (0 : ℝ) r, f s) := by
  have hc := (weighted_curvature_cauchy
    (D.profile_continuous.integrableOn_Icc.mono_set (Icc_subset_Icc le_rfl hr.2))
    D.acceleration_measurable.aestronglyMeasurable ((profile_positive_ae D) hr)
    (D.action_integrable.mono_set (Icc_subset_Icc le_rfl hr.2))).2
  have he : (∫ s in Icc (0 : ℝ) r, h s) = g r := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr.1]
    exact (slope_primitive D) hr
  rwa [he] at hc

private theorem profile_mass_le_max {x r M : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hr : r ∈ Icc (0 : ℝ) x) (hM : ∀ s ∈ Icc (0 : ℝ) x, f s ≤ M) :
    (∫ s in Icc (0 : ℝ) r, f s) ≤ r * M := by
  calc
    _ ≤ ∫ _s in Icc (0 : ℝ) r, M := by
      apply setIntegral_mono_on
        (D.profile_continuous.integrableOn_Icc.mono_set
          (Icc_subset_Icc le_rfl (hr.2.trans hx.2)))
        continuousOn_const.integrableOn_Icc measurableSet_Icc
      intro s hs
      exact hM s ⟨hs.1, hs.2.trans hr.2⟩
    _ = r * M := by
      simp [measureReal_def, Real.volume_Icc, hr.1, smul_eq_mul]

omit D in
private theorem maximum_cubic_algebra {x M A : ℝ} (hx : 0 ≤ x) (hM : 0 ≤ M)
    (hA : 0 ≤ A) (hbound : M ≤ x * sqrt (x * M * A)) :
    M ≤ x ^ 3 * A ∧ sqrt (x * M * A) ≤ x ^ 2 * A := by
  have harg : 0 ≤ x * M * A := mul_nonneg (mul_nonneg hx hM) hA
  have hsq := (sq_le_sq₀ hM (mul_nonneg hx (sqrt_nonneg _))).mpr hbound
  rw [mul_pow, sq_sqrt harg] at hsq
  have hproduct : M * M ≤ M * (x ^ 3 * A) := by
    nlinarith [hsq]
  have hMfinal : M ≤ x ^ 3 * A := by
    rcases hM.eq_or_lt with hm | hm
    · rw [← hm]
      positivity
    · exact (mul_le_mul_iff_right₀ hm).mp hproduct
  refine ⟨hMfinal, ?_⟩
  apply (sq_le_sq₀ (sqrt_nonneg _) (mul_nonneg (sq_nonneg x) hA)).mp
  rw [sq_sqrt harg]
  calc
    x * M * A ≤ x * (x ^ 3 * A) * A :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMfinal hx) hA
    _ = (x ^ 2 * A) ^ 2 := by ring

/-- The exact local estimates in the source, including its shrinking
action A(x), follow by realizing the maximum of the actual continuous
profile and applying the derived weighted Cauchy--Schwarz inequality. -/
theorem local_curvature_profile_bounds {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (∀ r ∈ Icc (0 : ℝ) x, f r ≤ x ^ 3 * curvatureAction f h x) ∧
    (∀ r ∈ Icc (0 : ℝ) x, |g r| ≤ x ^ 2 * curvatureAction f h x) := by
  obtain ⟨m, hm, hmMax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0 : ℝ) x).Nonempty from ⟨0, ⟨le_rfl, hx.1⟩⟩)
    (D.profile_continuous.mono (Icc_subset_Icc le_rfl hx.2))
  have hmMax' := isMaxOn_iff.mp hmMax
  let M := f m
  let A := curvatureAction f h x
  let C := sqrt (x * M * A)
  have hM : 0 ≤ M := (profile_nonnegative D) ⟨hm.1, hm.2.trans hx.2⟩
  have hA : 0 ≤ A := (curvatureAction_nonnegative D) hx
  have hC : 0 ≤ C := sqrt_nonneg _
  have harg : 0 ≤ x * M * A := mul_nonneg (mul_nonneg hx.1 hM) hA
  have hslope (r : ℝ) (hr : r ∈ Icc (0 : ℝ) x) : |g r| ≤ C := by
    have hr1 : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1, hr.2.trans hx.2⟩
    have hmass0 : 0 ≤ ∫ s in Icc (0 : ℝ) r, f s := by
      apply integral_nonneg_of_ae
      filter_upwards [(profile_positive_ae D) hr1] with s hs
      exact hs.le
    have hmass : (∫ s in Icc (0 : ℝ) r, f s) ≤ x * M :=
      ((profile_mass_le_max D) hx hr (fun s hs => hmMax' s hs)).trans
        (mul_le_mul_of_nonneg_right hr.2 hM)
    have hsquare : (g r) ^ 2 ≤ x * M * A := by
      calc
        _ ≤ curvatureAction f h r * (∫ s in Icc (0 : ℝ) r, f s) :=
          (slope_square_le_action_mass D) hr1
        _ ≤ A * (∫ s in Icc (0 : ℝ) r, f s) :=
          mul_le_mul_of_nonneg_right ((curvatureAction_mono D) hr1 hx hr.2) hmass0
        _ ≤ A * (x * M) := mul_le_mul_of_nonneg_left hmass hA
        _ = x * M * A := by ring
    apply (sq_le_sq₀ (abs_nonneg _) hC).mp
    simpa only [C, sq_abs, sq_sqrt harg] using hsquare
  have hMbound : M ≤ x * C := by
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := m) (C := C) (f := g) (by
        intro r hr
        rw [uIoc_of_le hm.1] at hr
        simpa only [Real.norm_eq_abs] using hslope r ⟨hr.1.le, hr.2.trans hm.2⟩)
    rw [(profile_primitive D) ⟨hm.1, hm.2.trans hx.2⟩, Real.norm_eq_abs,
      sub_zero, abs_of_nonneg hm.1] at hi
    calc
      M ≤ |f m| := le_abs_self _
      _ ≤ C * m := hi
      _ ≤ C * x := mul_le_mul_of_nonneg_left hm.2 hC
      _ = x * C := mul_comm _ _
  have hmax := maximum_cubic_algebra hx.1 hM hA hMbound
  constructor
  · intro r hr
    exact (hmMax' r hr).trans hmax.1
  · intro r hr
    exact (hslope r hr).trans hmax.2

/-- Polynomial control by the total finite curvature action. No
maximum, norm or derivative estimate is supplied as a hypothesis. -/
theorem total_curvature_profile_bounds {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    f r ≤ curvatureAction f h 1 * r ^ 3 ∧
      |g r| ≤ curvatureAction f h 1 * r ^ 2 := by
  have hlocal := (local_curvature_profile_bounds D) hr
  have haction := (curvatureAction_mono D) hr ⟨zero_le_one, le_rfl⟩ hr.2
  constructor
  · calc
      f r ≤ r ^ 3 * curvatureAction f h r := hlocal.1 r ⟨hr.1, le_rfl⟩
      _ ≤ r ^ 3 * curvatureAction f h 1 :=
        mul_le_mul_of_nonneg_left haction (pow_nonneg hr.1 3)
      _ = curvatureAction f h 1 * r ^ 3 := mul_comm _ _
  · calc
      |g r| ≤ r ^ 2 * curvatureAction f h r := hlocal.2 r ⟨hr.1, le_rfl⟩
      _ ≤ r ^ 2 * curvatureAction f h 1 :=
        mul_le_mul_of_nonneg_left haction (sq_nonneg r)
      _ = curvatureAction f h 1 * r ^ 2 := mul_comm _ _

theorem slope_le_total_curvature_action {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    |g r| ≤ curvatureAction f h 1 := by
  have hr2 : r ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg hr.1 (sub_nonneg.mpr hr.2)]
  exact ((total_curvature_profile_bounds D) hr).2.trans
    (by simpa only [mul_one] using (mul_le_mul_of_nonneg_left hr2
      ((curvatureAction_nonnegative D) ⟨zero_le_one, le_rfl⟩)))

theorem total_curvature_action_positive (hf1 : f 1 = 1) :
    0 < curvatureAction f h 1 := by
  have hb := ((total_curvature_profile_bounds D) ⟨zero_le_one, le_rfl⟩).1
  simp only [hf1, one_pow, mul_one] at hb
  exact zero_lt_one.trans_le hb

theorem curvatureAction_continuous : ContinuousOn (curvatureAction f h) (Icc (0 : ℝ) 1) :=
  intervalIntegral.continuousOn_primitive_Icc D.action_integrable

omit D in
@[simp] theorem curvatureAction_zero : curvatureAction f h 0 = 0 := by
  simp [curvatureAction]

theorem curvatureAction_tip_tendsto :
    Tendsto (curvatureAction f h) (𝓝[Icc (0 : ℝ) 1] 0) (𝓝 0) := by
  simpa only [ContinuousWithinAt, curvatureAction_zero] using
    (curvatureAction_continuous D) 0 ⟨le_rfl, zero_le_one⟩

/-- The source's vanishing cubic quotient uses A(x) tending to zero,
not merely the weaker estimate by total action. -/
theorem profile_cubic_quotient_tip_tendsto :
    Tendsto (fun r => f r / r ^ 3) (𝓝[Icc (0 : ℝ) 1] 0) (𝓝 0) := by
  apply squeeze_zero' ?_ ?_ (curvatureAction_tip_tendsto D)
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact div_nonneg ((profile_nonnegative D) hr) (pow_nonneg hr.1 3)
  · filter_upwards [self_mem_nhdsWithin] with r hr
    rcases hr.1.eq_or_lt with hr0 | hr0
    · simp [← hr0, D.profile_zero]
    · apply (div_le_iff₀ (pow_pos hr0 3)).mpr
      simpa only [mul_comm] using
        ((local_curvature_profile_bounds D) hr).1 r ⟨hr.1, le_rfl⟩

theorem slope_quadratic_quotient_tip_tendsto :
    Tendsto (fun r => |g r| / r ^ 2) (𝓝[Icc (0 : ℝ) 1] 0) (𝓝 0) := by
  apply squeeze_zero' ?_ ?_ (curvatureAction_tip_tendsto D)
  · filter_upwards [self_mem_nhdsWithin] with r _hr
    exact div_nonneg (abs_nonneg _) (sq_nonneg _)
  · filter_upwards [self_mem_nhdsWithin] with r hr
    rcases hr.1.eq_or_lt with hr0 | hr0
    · simp [← hr0, D.slope_zero]
    · apply (div_le_iff₀ (pow_pos hr0 2)).mpr
      simpa only [mul_comm] using
        ((local_curvature_profile_bounds D) hr).2 r ⟨hr.1, le_rfl⟩

end UV.WeightedRadialCurvature

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Curvature-action estimate audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.WeightedRadialCurvature.weighted_curvature_cauchy,
    `UV.WeightedRadialCurvature.primitive_from_local_identity,
    `UV.WeightedRadialCurvature.profile_nonnegative,
    `UV.WeightedRadialCurvature.profile_positive_ae,
    `UV.WeightedRadialCurvature.acceleration_integrable,
    `UV.WeightedRadialCurvature.slope_primitive,
    `UV.WeightedRadialCurvature.profile_primitive,
    `UV.WeightedRadialCurvature.curvatureAction_nonnegative,
    `UV.WeightedRadialCurvature.curvatureAction_mono,
    `UV.WeightedRadialCurvature.slope_square_le_action_mass,
    `UV.WeightedRadialCurvature.local_curvature_profile_bounds,
    `UV.WeightedRadialCurvature.total_curvature_profile_bounds,
    `UV.WeightedRadialCurvature.slope_le_total_curvature_action,
    `UV.WeightedRadialCurvature.total_curvature_action_positive,
    `UV.WeightedRadialCurvature.curvatureAction_continuous,
    `UV.WeightedRadialCurvature.curvatureAction_zero,
    `UV.WeightedRadialCurvature.curvatureAction_tip_tendsto,
    `UV.WeightedRadialCurvature.profile_cubic_quotient_tip_tendsto,
    `UV.WeightedRadialCurvature.slope_quadratic_quotient_tip_tendsto]
  for name in roots do
    unless env.contains name do throwError "Missing curvature-action estimate root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.WeightedRadialCurvature).isPrefixOf name ||
        name.toString.startsWith "_private.UV.CompletionWeightedRadialCurvatureEstimate"
      then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in roots do Lean.CollectAxioms.collect name
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved curvature-action estimate axiom {dependency}"
  Lean.logInfo m!"Curvature-action estimate roots passed: {roots.size}"
  Lean.logInfo m!"Curvature-action estimate namespace audit passed: {names.length}"
  Lean.logInfo m!"Curvature-action estimate transitive axioms: {state.axioms.toList}"
