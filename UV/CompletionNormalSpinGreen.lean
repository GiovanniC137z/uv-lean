import UV.CompletionNormalSpinFundamental
import UV.CompletionBoundedRadialKernel
import Lean.Util.CollectAxioms

/-! The actual bounded Green integral operator for the repulsive spin
potential. Its kernel is built from the two literal zero-energy
solutions. The normalization is their positive Wronskian. The estimate
0 ≤ K(r,s) ≤ min(r,s) on the radial interval gives a compact symmetric
operator on the existing L²(dr), including the singular tip.
-/

noncomputable section
open Real Set Filter MeasureTheory
open UV.CollarEigenmode (RealRadialL2)
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped Topology

namespace UV.NormalSpin

theorem primitive_upper {ν r : ℝ} (hν : 0 < ν) (hr : 0 ≤ r) :
    primitive ν r ≤ r * weight ν r := by
  have h := intervalIntegral.integral_mono_on hr
    ((weight_continuous ν).intervalIntegrable 0 r)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => weight ν r) volume 0 r)
    (fun s hs => weight_monotone_on hν hs.1 hr hs.2)
  simpa only [primitive, intervalIntegral.integral_const, sub_zero, smul_eq_mul] using h

theorem growth_weight {ν r : ℝ} (hν : 0 < ν) (hr : 0 < r) :
    growth ν r * weight ν r = exp (-ν/(3*r^3)) := by
  rw [growth, weight_of_positive hν hr, ← exp_add]
  congr 1
  ring

theorem left_bounds {ν r : ℝ} (hν : 0 < ν) (hr : 0 ≤ r) :
    0 ≤ leftSolution ν r ∧ leftSolution ν r ≤ r := by
  rcases eq_or_lt_of_le hr with heq | hpos
  · subst r
    simp only [left_zero, le_refl, and_self]
  have hn : 0 ≤ leftSolution ν r := (left_positive hν hpos).le
  refine ⟨hn, ?_⟩
  calc
    leftSolution ν r ≤ growth ν r * (r*weight ν r) :=
      mul_le_mul_of_nonneg_left (primitive_upper hν hr) (exp_pos _).le
    _ = r * exp (-ν/(3*r^3)) := by rw [mul_left_comm, growth_weight hν hpos]
    _ ≤ r := mul_le_of_le_one_right hr
      (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hν.le) (by positivity)))

theorem left_continuousOn {ν h : ℝ} (hν : 0 < ν) :
    ContinuousOn (leftSolution ν) (Icc 0 h) := by
  intro r hr
  rcases lt_or_eq_of_le hr.1 with hpos | heq
  · exact (left_derivative ν hpos).continuousAt.continuousWithinAt
  · subst r
    rw [ContinuousWithinAt, left_zero]
    apply squeeze_zero'
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact (left_bounds hν hs.1).1
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact (left_bounds hν hs.1).2
    · exact continuousWithinAt_id.tendsto

theorem right_bounds {ν r : ℝ} (_hν : 0 < ν) (hr : r ∈ Ioc (0 : ℝ) 1) :
    0 ≤ rightSolution ν r ∧ rightSolution ν r ≤ growth ν r * normalization ν := by
  constructor
  · rw [rightSolution, primitive_complement]
    exact mul_nonneg (exp_pos _).le
      (intervalIntegral.integral_nonneg_of_forall hr.2 (weight_nonnegative ν))
  · exact mul_le_mul_of_nonneg_left
      (sub_le_self _ (primitive_nonnegative ν hr.1.le)) (exp_pos _).le

theorem separated_growth_bound {ν r s : ℝ} (hν : 0 < ν)
    (hr : 0 < r) (hrs : r ≤ s) :
    growth ν r * weight ν r * growth ν s ≤ 1 := by
  have hs : 0 < s := hr.trans_le hrs
  rw [growth_weight hν hr, growth, ← exp_add, exp_le_one_iff]
  have hq : ν/(3*s^3) ≤ ν/(3*r^3) :=
    div_le_div_of_nonneg_left hν.le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hrs 3) (by norm_num))
  rw [neg_div]
  linarith

def green (ν r s : ℝ) : ℝ :=
  leftSolution ν (min r s) * rightSolution ν (max r s) / normalization ν

theorem green_symmetric (ν r s : ℝ) : green ν r s = green ν s r := by
  rw [green, green, min_comm r s, max_comm r s]

theorem green_bounds {ν r s : ℝ} (hν : 0 < ν)
    (hr : r ∈ Ioc (0 : ℝ) 1) (hs : s ∈ Ioc (0 : ℝ) 1) :
    0 ≤ green ν r s ∧ green ν r s ≤ min r s := by
  let l := min r s
  let u := max r s
  have hl : 0 < l := lt_min hr.1 hs.1
  have hu : u ∈ Ioc (0 : ℝ) 1 :=
    ⟨hr.1.trans_le (le_max_left _ _), max_le hr.2 hs.2⟩
  have hlu : l ≤ u := (min_le_left _ _).trans (le_max_left _ _)
  have hZ := normalization_positive hν
  have hLn := (left_positive hν hl).le
  have hR := right_bounds hν hu
  constructor
  · exact div_nonneg (mul_nonneg hLn hR.1) hZ.le
  · change leftSolution ν l * rightSolution ν u / normalization ν ≤ l
    apply (div_le_iff₀ hZ).mpr
    calc
      leftSolution ν l * rightSolution ν u ≤
          (growth ν l * (l*weight ν l)) * (growth ν u * normalization ν) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left (primitive_upper hν hl.le) (exp_pos _).le)
          hR.2 hR.1
          (mul_nonneg (exp_pos _).le (mul_nonneg hl.le (weight_nonnegative ν l)))
      _ = (l*normalization ν) * (growth ν l*weight ν l*growth ν u) := by ring
      _ ≤ l*normalization ν :=
        mul_le_of_le_one_right (mul_nonneg hl.le hZ.le) (separated_growth_bound hν hl hlu)

theorem green_positive {ν r s : ℝ} (hν : 0 < ν)
    (hr : r ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1) :
    0 < green ν r s :=
  div_pos (mul_pos (left_positive hν (lt_min hr.1 hs.1))
    (right_positive hν ⟨hr.1.trans_le (le_max_left _ _), max_lt hr.2 hs.2⟩))
    (normalization_positive hν)

theorem green_measurable (ν : ℝ) : Measurable (fun p : ℝ × ℝ => green ν p.1 p.2) := by
  have hg : Measurable (growth ν) := by unfold growth; fun_prop
  have hp := (primitive_continuous ν).measurable
  have hL : Measurable (leftSolution ν) := hg.mul hp
  have hR : Measurable (rightSolution ν) := hg.mul (measurable_const.sub hp)
  exact ((hL.comp (measurable_fst.min measurable_snd)).mul
    (hR.comp (measurable_fst.max measurable_snd))).div_const (normalization ν)

def kernel (ν r s : ℝ) : ℝ :=
  if r ∈ Ioc (0 : ℝ) 1 ∧ s ∈ Ioc (0 : ℝ) 1 then green ν r s else 0

theorem kernel_symmetric (ν r s : ℝ) : kernel ν r s = kernel ν s r := by
  simp only [kernel, and_comm, green_symmetric ν r s]

theorem kernel_measurable (ν : ℝ) : Measurable (fun p : ℝ × ℝ => kernel ν p.1 p.2) :=
  (green_measurable ν).ite
    ((measurableSet_Ioc.preimage measurable_fst).inter
      (measurableSet_Ioc.preimage measurable_snd)) measurable_const

theorem kernel_nonnegative {ν : ℝ} (hν : 0 < ν) (r s : ℝ) : 0 ≤ kernel ν r s := by
  unfold kernel
  split_ifs with h
  · exact (green_bounds hν h.1 h.2).1
  · exact le_rfl

theorem kernel_bound {ν : ℝ} (hν : 0 < ν) (r s : ℝ) : ‖kernel ν r s‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (kernel_nonnegative hν r s)]
  unfold kernel
  split_ifs with h
  · exact ((green_bounds hν h.1 h.2).2.trans (min_le_left _ _)).trans h.1.2
  · norm_num

theorem kernel_boundary (ν s : ℝ) : kernel ν 0 s = 0 ∧ kernel ν 1 s = 0 := by
  constructor
  · simp [kernel]
  · unfold kernel
    split_ifs with h
    · rw [green, min_eq_right h.2.2, max_eq_left h.2.2, right_one, mul_zero, zero_div]
    · rfl

def boundedKernel {ν : ℝ} (hν : 0 < ν) : UV.WeightedRadialKernel.BoundedKernel where
  value := kernel ν
  measurable := kernel_measurable ν
  symmetric := kernel_symmetric ν
  bound := 1
  bound_nonneg := zero_le_one
  norm_le := kernel_bound hν

def greenOperator {ν : ℝ} (hν : 0 < ν) : RealRadialL2 →L[ℝ] RealRadialL2 :=
  UV.WeightedRadialKernel.integralOperator (boundedKernel hν)

theorem greenOperator_coe {ν : ℝ} (hν : 0 < ν) (f : RealRadialL2) :
    ∀ᵐ r ∂radialMeasure, greenOperator hν f r = ∫ s, kernel ν r s * f s ∂radialMeasure :=
  UV.WeightedRadialKernel.integralOperator_coe (boundedKernel hν) f

theorem greenOperator_compact {ν : ℝ} (hν : 0 < ν) : IsCompactOperator (greenOperator hν) :=
  UV.WeightedRadialKernel.integralOperator_compact (boundedKernel hν)

theorem greenOperator_symmetric {ν : ℝ} (hν : 0 < ν) :
    (greenOperator hν).toLinearMap.IsSymmetric :=
  UV.WeightedRadialKernel.integralOperator_symmetric (boundedKernel hν)

theorem greenOperator_eigenbasis {ν : ℝ} (hν : 0 < ν) :
    ∃ (ι : Type) (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ),
      ∀ i, greenOperator hν (b i) = e i • b i :=
  UV.WeightedRadialKernel.integralOperator_eigenbasis (boundedKernel hν)

end UV.NormalSpin

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Normal spin Green audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.NormalSpin.primitive_upper,
    `UV.NormalSpin.growth_weight,
    `UV.NormalSpin.left_bounds,
    `UV.NormalSpin.left_continuousOn,
    `UV.NormalSpin.right_bounds,
    `UV.NormalSpin.separated_growth_bound,
    `UV.NormalSpin.green_symmetric,
    `UV.NormalSpin.green_bounds,
    `UV.NormalSpin.green_positive,
    `UV.NormalSpin.green_measurable,
    `UV.NormalSpin.kernel_symmetric,
    `UV.NormalSpin.kernel_measurable,
    `UV.NormalSpin.kernel_nonnegative,
    `UV.NormalSpin.kernel_bound,
    `UV.NormalSpin.kernel_boundary,
    `UV.NormalSpin.greenOperator_coe,
    `UV.NormalSpin.greenOperator_compact,
    `UV.NormalSpin.greenOperator_symmetric,
    `UV.NormalSpin.greenOperator_eigenbasis]
  for name in roots do
    unless env.contains name do throwError "Missing normal spin Green root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved normal spin Green axiom {dependency}"
  Lean.logInfo m!"Normal spin Green roots passed: {roots.size}"
  Lean.logInfo m!"Normal spin Green namespace audit passed: {names.length}"
  Lean.logInfo m!"Normal spin Green transitive axioms: {state.axioms.toList}"
