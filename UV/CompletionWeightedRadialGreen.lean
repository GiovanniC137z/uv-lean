import UV.CompletionBoundedRadialKernel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Lean.Util.CollectAxioms

/-! The explicit Green kernel for a variable positive radial profile.

The radial coordinate t(r)=integral_r^1 1/f sends the weighted equation
to the constant-coefficient charged equation. The half-line Dirichlet
image kernel is written explicitly below. Identifying its endpoint
with the source Friedrichs tip requires the separately proved divergence
of this clock at zero. Multiplying by the
two square roots of f realizes the weighted f(r)dr problem on the same
ordinary radial L2 space used by the operator constructions.

This file constructs the concrete bounded compact symmetric integral
operator. Identification of its inverse with the closed weighted form,
and the ground-state moment argument, are separate following steps.
-/

noncomputable section
open MeasureTheory Set Filter Real
open UV.CollarEigenmode (RealRadialL2)
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped Topology InnerProductSpace

namespace UV.WeightedRadial

/-- Constant continuation outside the closed profile interval supplies
global continuous data without changing the prescribed radial chart. -/
def profileExtension (f : ℝ → ℝ) (r : ℝ) : ℝ := f (max 0 (min r 1))

theorem profileExtension_eq (f : ℝ → ℝ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    profileExtension f r = f r := by
  simp only [profileExtension, min_eq_left hr.2, max_eq_right hr.1]

theorem profileExtension_continuous (f : ℝ → ℝ) (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    Continuous (profileExtension f) := by
  apply hf.comp_continuous (continuous_const.max (continuous_id.min continuous_const))
  intro r
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

theorem profileExtension_positive (f : ℝ → ℝ)
    (hpos : ∀ r ∈ Ioc (0 : ℝ) 1, 0 < f r) :
    ∀ r : ℝ, 0 < r → 0 < profileExtension f r := by
  intro r hr
  have hmin : 0 < min r 1 := lt_min hr zero_lt_one
  rw [profileExtension, max_eq_right hmin.le]
  exact hpos _ ⟨hmin, min_le_right _ _⟩

theorem profileExtension_bounded (f : ℝ → ℝ) (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r ∈ Ioc (0 : ℝ) 1, profileExtension f r ≤ B := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine ⟨max 0 C, le_max_left _ _, ?_⟩
  intro r hr
  rw [profileExtension_eq f ⟨hr.1.le, hr.2⟩]
  have hCr : |f r| ≤ C := by
    simpa only [Real.norm_eq_abs] using hC r ⟨hr.1.le, hr.2⟩
  exact (le_abs_self _).trans (hCr.trans (le_max_right _ _))

def dirichletImageGreen (c x y : ℝ) : ℝ :=
  (Real.exp (-c * |x - y|) - Real.exp (-c * (x + y))) / (2 * c)

theorem dirichletImageGreen_symmetric (c x y : ℝ) :
    dirichletImageGreen c x y = dirichletImageGreen c y x := by
  simp only [dirichletImageGreen, abs_sub_comm x y, add_comm x y]

theorem dirichletImageGreen_boundary (c x : ℝ) (hx : 0 ≤ x) :
    dirichletImageGreen c 0 x = 0 ∧ dirichletImageGreen c x 0 = 0 := by
  simp [dirichletImageGreen, abs_of_nonneg hx]

theorem dirichletImageGreen_bounds {c x y : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ dirichletImageGreen c x y ∧ dirichletImageGreen c x y ≤ (2 * c)⁻¹ := by
  have ha : |x - y| ≤ x + y := (abs_le.mpr ⟨by linarith, by linarith⟩)
  have horder : Real.exp (-c * (x + y)) ≤ Real.exp (-c * |x - y|) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ha (neg_nonpos.mpr hc.le))
  have htop : Real.exp (-c * |x - y|) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hc.le) (abs_nonneg _))
  constructor
  · exact div_nonneg (sub_nonneg.mpr horder) (by positivity)
  · unfold dirichletImageGreen
    rw [← one_div]
    exact div_le_div_of_nonneg_right
      ((sub_le_self _ (Real.exp_nonneg _)).trans htop) (by positivity)

theorem dirichletImageGreen_pos {c x y : ℝ} (hc : 0 < c) (hx : 0 < x) (hy : 0 < y) :
    0 < dirichletImageGreen c x y := by
  have ha : |x - y| < x + y := abs_lt.mpr ⟨by linarith, by linarith⟩
  have he : Real.exp (-c * (x + y)) < Real.exp (-c * |x - y|) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left ha (neg_lt_zero.mpr hc))
  exact div_pos (sub_pos.mpr he) (by positivity)

theorem dirichletImageGreen_continuous (c : ℝ) :
    Continuous (fun p : ℝ × ℝ => dirichletImageGreen c p.1 p.2) := by
  unfold dirichletImageGreen
  fun_prop

def profileClock (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  if 0 < r then ∫ s in r..(1 : ℝ), (f s)⁻¹ else 0

theorem profile_inverse_continuousOn (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) :
    ContinuousOn (fun r => (f r)⁻¹) (Ioi 0) :=
  hf.continuousOn.inv₀ fun r hr => (hpos r hr).ne'

theorem profile_inverse_intervalIntegrable (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) {r : ℝ} (hr : 0 < r) :
    IntervalIntegrable (fun s => (f s)⁻¹) volume r 1 := by
  apply ContinuousOn.intervalIntegrable
  apply (profile_inverse_continuousOn f hf hpos).mono
  intro x hx
  have hm : 0 < min r 1 := lt_min hr zero_lt_one
  exact hm.trans_le hx.1

private theorem profile_primitive_hasDerivAt (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x => ∫ s in x..(1 : ℝ), (f s)⁻¹) (-(f r)⁻¹) r :=
  intervalIntegral.integral_hasDerivAt_left (profile_inverse_intervalIntegrable f hf hpos hr)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi
      (profile_inverse_continuousOn f hf hpos) r hr)
    (hf.continuousAt.inv₀ (hpos r hr).ne')

theorem profileClock_hasDerivAt (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (profileClock f) (-(f r)⁻¹) r := by
  apply (profile_primitive_hasDerivAt f hf hpos hr).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with x hx
  exact if_pos (show 0 < x from hx)

theorem profileClock_continuousOn (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) :
    ContinuousOn (profileClock f) (Ioi 0) :=
  fun _ hr => (profileClock_hasDerivAt f hf hpos hr).continuousAt.continuousWithinAt

theorem profileClock_measurable (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) : Measurable (profileClock f) := by
  have hcont : ContinuousOn (fun r => ∫ s in r..(1 : ℝ), (f s)⁻¹) (Ioi 0) :=
    fun r hr => (profile_primitive_hasDerivAt f hf hpos hr).continuousAt.continuousWithinAt
  exact hcont.measurable_piecewise continuous_const.continuousOn measurableSet_Ioi

theorem profileClock_nonneg (f : ℝ → ℝ)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    0 ≤ profileClock f r := by
  rw [profileClock, if_pos hr.1]
  exact intervalIntegral.integral_nonneg hr.2 fun s hs =>
    (inv_pos.mpr (hpos s (hr.1.trans_le hs.1))).le

theorem profileClock_pos (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    0 < profileClock f r := by
  rw [profileClock, if_pos hr.1]
  apply intervalIntegral.integral_pos hr.2
  · exact (profile_inverse_continuousOn f hf hpos).mono
      fun s hs => hr.1.trans_le hs.1
  · intro s hs
    exact (inv_pos.mpr (hpos s (hr.1.trans hs.1))).le
  · exact ⟨1, ⟨hr.2.le, le_rfl⟩, inv_pos.mpr (hpos 1 zero_lt_one)⟩

@[simp] theorem profileClock_one (f : ℝ → ℝ) : profileClock f 1 = 0 := by
  simp [profileClock]

/-- The two factors of sqrt(f) transport the literal f(r)dr radial
Green operator to ordinary L2(dr); they are not extra smoothing. -/
def weightedGreen (f : ℝ → ℝ) (c r s : ℝ) : ℝ :=
  if r ∈ Ioc (0 : ℝ) 1 ∧ s ∈ Ioc (0 : ℝ) 1 then
    Real.sqrt (f r) * dirichletImageGreen c (profileClock f r) (profileClock f s) *
      Real.sqrt (f s)
  else 0

theorem weightedGreen_symmetric (f : ℝ → ℝ) (c r s : ℝ) :
    weightedGreen f c r s = weightedGreen f c s r := by
  by_cases hr : r ∈ Ioc (0 : ℝ) 1 <;> by_cases hs : s ∈ Ioc (0 : ℝ) 1
  · simp only [weightedGreen, hr, hs, and_self, if_true,
      dirichletImageGreen_symmetric c (profileClock f s) (profileClock f r)]
    ring
  · simp [weightedGreen, hr, hs]
  · simp [weightedGreen, hr, hs]
  · simp [weightedGreen, hr, hs]

theorem weightedGreen_measurable (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) (c : ℝ) :
    Measurable (fun p : ℝ × ℝ => weightedGreen f c p.1 p.2) := by
  have hclock := profileClock_measurable f hf hpos
  have hbase : Measurable (fun p : ℝ × ℝ =>
      Real.sqrt (f p.1) * dirichletImageGreen c (profileClock f p.1) (profileClock f p.2) *
        Real.sqrt (f p.2)) :=
    ((hf.measurable.comp measurable_fst).sqrt.mul
      ((dirichletImageGreen_continuous c).measurable.comp
        ((hclock.comp measurable_fst).prodMk (hclock.comp measurable_snd)))).mul
      ((hf.measurable.comp measurable_snd).sqrt)
  exact hbase.ite (measurableSet_Ioc.prod measurableSet_Ioc) measurable_const

theorem weightedGreen_nonneg (f : ℝ → ℝ)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) {c : ℝ} (hc : 0 < c) (r s : ℝ) :
    0 ≤ weightedGreen f c r s := by
  unfold weightedGreen
  split_ifs with h
  · exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (dirichletImageGreen_bounds hc (profileClock_nonneg f hpos h.1)
        (profileClock_nonneg f hpos h.2)).1) (Real.sqrt_nonneg _)
  · exact le_rfl

theorem weightedGreen_pos (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) {c r s : ℝ}
    (hc : 0 < c) (hr : r ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1) :
    0 < weightedGreen f c r s := by
  rw [weightedGreen, if_pos ⟨⟨hr.1, hr.2.le⟩, ⟨hs.1, hs.2.le⟩⟩]
  exact mul_pos (mul_pos (Real.sqrt_pos.mpr (hpos r hr.1))
    (dirichletImageGreen_pos hc (profileClock_pos f hf hpos hr)
      (profileClock_pos f hf hpos hs))) (Real.sqrt_pos.mpr (hpos s hs.1))

theorem weightedGreen_bound (f : ℝ → ℝ)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (hbound : ∀ r ∈ Ioc (0 : ℝ) 1, f r ≤ B) (r s : ℝ) :
    ‖weightedGreen f c r s‖ ≤ B * (2 * c)⁻¹ := by
  rw [Real.norm_of_nonneg (weightedGreen_nonneg f hpos hc r s)]
  unfold weightedGreen
  split_ifs with h
  · have hroots : Real.sqrt (f r) * Real.sqrt (f s) ≤ B := by
      calc
        _ ≤ Real.sqrt B * Real.sqrt B :=
          mul_le_mul (Real.sqrt_le_sqrt (hbound r h.1))
            (Real.sqrt_le_sqrt (hbound s h.2)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = B := Real.mul_self_sqrt hB
    have hg := (dirichletImageGreen_bounds hc (profileClock_nonneg f hpos h.1)
      (profileClock_nonneg f hpos h.2))
    calc
      _ = (Real.sqrt (f r) * Real.sqrt (f s)) *
          dirichletImageGreen c (profileClock f r) (profileClock f s) := by ring
      _ ≤ B * (2 * c)⁻¹ := mul_le_mul hroots hg.2 hg.1 hB
  · positivity

theorem weightedGreen_boundary (f : ℝ → ℝ)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) (c s : ℝ) :
    weightedGreen f c 0 s = 0 ∧ weightedGreen f c 1 s = 0 := by
  constructor
  · simp [weightedGreen]
  · by_cases hs : s ∈ Ioc (0 : ℝ) 1
    · simp only [weightedGreen, (show (1 : ℝ) ∈ Ioc (0 : ℝ) 1 by norm_num), hs, and_self, if_true, profileClock_one,
        (dirichletImageGreen_boundary c (profileClock f s) (profileClock_nonneg f hpos hs)).1,
        mul_zero, zero_mul]
    · simp [weightedGreen, hs]

def weightedGreenBounded (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (hbound : ∀ r ∈ Ioc (0 : ℝ) 1, f r ≤ B) : UV.WeightedRadialKernel.BoundedKernel where
  value := weightedGreen f c
  measurable := weightedGreen_measurable f hf hpos c
  symmetric := weightedGreen_symmetric f c
  bound := B * (2 * c)⁻¹
  bound_nonneg := by positivity
  norm_le := weightedGreen_bound f hpos hc hB hbound

def weightedGreenOperator (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (hbound : ∀ r ∈ Ioc (0 : ℝ) 1, f r ≤ B) : RealRadialL2 →L[ℝ] RealRadialL2 :=
  UV.WeightedRadialKernel.integralOperator (weightedGreenBounded f hf hpos hc hB hbound)

theorem weightedGreenOperator_coe (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (hbound : ∀ r ∈ Ioc (0 : ℝ) 1, f r ≤ B) (u : RealRadialL2) :
    ∀ᵐ r ∂radialMeasure, weightedGreenOperator f hf hpos hc hB hbound u r =
      ∫ s, weightedGreen f c r s * u s ∂radialMeasure :=
  UV.WeightedRadialKernel.integralOperator_coe _ u

theorem weightedGreenOperator_compact_symmetric (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (hbound : ∀ r ∈ Ioc (0 : ℝ) 1, f r ≤ B) :
    IsCompactOperator (weightedGreenOperator f hf hpos hc hB hbound) ∧
      (weightedGreenOperator f hf hpos hc hB hbound).toLinearMap.IsSymmetric :=
  ⟨UV.WeightedRadialKernel.integralOperator_compact _,
    UV.WeightedRadialKernel.integralOperator_symmetric _⟩

end UV.WeightedRadial

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Weighted radial Green audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.WeightedRadial.profileExtension_eq,
    `UV.WeightedRadial.profileExtension_continuous,
    `UV.WeightedRadial.profileExtension_positive,
    `UV.WeightedRadial.profileExtension_bounded,
    `UV.WeightedRadial.dirichletImageGreen_symmetric,
    `UV.WeightedRadial.dirichletImageGreen_boundary,
    `UV.WeightedRadial.dirichletImageGreen_bounds,
    `UV.WeightedRadial.dirichletImageGreen_pos,
    `UV.WeightedRadial.dirichletImageGreen_continuous,
    `UV.WeightedRadial.profile_inverse_continuousOn,
    `UV.WeightedRadial.profile_inverse_intervalIntegrable,
    `UV.WeightedRadial.profileClock_hasDerivAt,
    `UV.WeightedRadial.profileClock_continuousOn,
    `UV.WeightedRadial.profileClock_measurable,
    `UV.WeightedRadial.profileClock_nonneg,
    `UV.WeightedRadial.profileClock_pos,
    `UV.WeightedRadial.profileClock_one,
    `UV.WeightedRadial.weightedGreen_symmetric,
    `UV.WeightedRadial.weightedGreen_measurable,
    `UV.WeightedRadial.weightedGreen_nonneg,
    `UV.WeightedRadial.weightedGreen_pos,
    `UV.WeightedRadial.weightedGreen_bound,
    `UV.WeightedRadial.weightedGreen_boundary,
    `UV.WeightedRadial.weightedGreenOperator_coe,
    `UV.WeightedRadial.weightedGreenOperator_compact_symmetric]
  for name in roots do
    unless env.contains name do throwError "Missing weighted radial Green root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved weighted radial Green axiom {dependency}"
  Lean.logInfo m!"Weighted radial Green roots passed: {roots.size}"
  Lean.logInfo m!"Weighted radial Green namespace audit passed: {names.length}"
  Lean.logInfo m!"Weighted radial Green transitive axioms: {state.axioms.toList}"
