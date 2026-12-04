import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic
import Lean.Util.CollectAxioms

/-!
Finite interval consequences of the pinned library's epsilon-delta definition
of absolute continuity.  These statements will be used with the actual finite
disjoint ball families in the Besicovitch covering theorem.  No primitive
identity or null-image property is an assumption.
-/

noncomputable section

open Set MeasureTheory Metric
open scoped BigOperators ENNReal Topology

namespace UV.AbsoluteContinuity

/-- The ordinary AC modulus also controls a family indexed by any finite type. -/
theorem finite_family_modulus {f : ℝ → ℝ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ {ι : Type} [Fintype ι] (x y : ι → ℝ),
      (∀ i, x i ∈ uIcc a b ∧ y i ∈ uIcc a b) →
      Pairwise (fun i j => Disjoint (uIoc (x i) (y i)) (uIoc (x j) (y j))) →
      (∑ i, dist (x i) (y i)) < δ →
      (∑ i, dist (f (x i)) (f (y i))) < ε := by
  classical
  obtain ⟨δ, hδ, hcontrol⟩ := (absolutelyContinuousOnInterval_iff f a b).mp hf ε hε
  refine ⟨δ, hδ, ?_⟩
  intro ι _ x y hxy hdis hlength
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let I : ℕ → ℝ × ℝ := fun k =>
    if hk : k < Fintype.card ι then (x (e ⟨k, hk⟩), y (e ⟨k, hk⟩)) else (a, a)
  have hsum (g : ℝ → ℝ) :
      (∑ k ∈ Finset.range (Fintype.card ι), dist (g (I k).1) (g (I k).2)) =
        ∑ i, dist (g (x i)) (g (y i)) := by
    rw [Finset.sum_range]
    simp only [I, Fin.is_lt, dif_pos]
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  have hwithin : (Fintype.card ι, I) ∈
      AbsolutelyContinuousOnInterval.disjWithin a b := by
    constructor
    · intro k hk
      have hk' : k < Fintype.card ι := Finset.mem_range.mp hk
      simpa only [I, dif_pos hk'] using hxy (e ⟨k, hk'⟩)
    · intro k hk l hl hkl
      have hk' : k < Fintype.card ι := Finset.mem_range.mp hk
      have hl' : l < Fintype.card ι := Finset.mem_range.mp hl
      have hne : e ⟨k, hk'⟩ ≠ e ⟨l, hl'⟩ := by
        intro h
        exact hkl (congrArg Fin.val (e.injective h))
      simpa only [Function.onFun,I, dif_pos hk', dif_pos hl'] using hdis hne
  have hlen : (∑ k ∈ Finset.range (Fintype.card ι), dist (I k).1 (I k).2) < δ := by
    exact (show (∑ k ∈ Finset.range (Fintype.card ι), dist (I k).1 (I k).2) = ∑ i, dist (x i) (y i) from hsum id).trans_lt hlength
  have h := hcontrol (Fintype.card ι, I) hwithin hlen
  simpa only [hsum f] using h

/-- A continuous scalar function on a closed ball attains both ends of its
range, so the image measure is bounded by one actual endpoint difference. -/
theorem closed_ball_image_witness {f : ℝ → ℝ} {c r : ℝ} (hr : 0 ≤ r)
    (hf : ContinuousOn f (closedBall c r)) :
    ∃ x ∈ closedBall c r, ∃ y ∈ closedBall c r,
      volume (f '' closedBall c r) ≤ ENNReal.ofReal (dist (f x) (f y)) := by
  obtain ⟨x, hx, hxmin⟩ := (isCompact_closedBall c r).exists_isMinOn
    (nonempty_closedBall.mpr hr) hf
  obtain ⟨y, hy, hymax⟩ := (isCompact_closedBall c r).exists_isMaxOn
    (nonempty_closedBall.mpr hr) hf
  have hxmin' := isMinOn_iff.mp hxmin
  have hymax' := isMaxOn_iff.mp hymax
  refine ⟨x, hx, y, hy, ?_⟩
  calc
    volume (f '' closedBall c r) ≤ volume (uIcc (f x) (f y)) := by
      apply measure_mono
      rintro z ⟨w, hw, rfl⟩
      exact Icc_subset_uIcc ⟨hxmin' w hw, hymax' w hw⟩
    _ = ENNReal.ofReal (dist (f x) (f y)) := by
      simp only [Real.volume_interval, Real.dist_eq, abs_sub_comm]

/-- Two points in a real closed ball span an unordered interval in that ball. -/
theorem unordered_interval_subset_closed_ball {c r x y : ℝ}
    (hx : x ∈ closedBall c r) (hy : y ∈ closedBall c r) :
    uIcc x y ⊆ closedBall c r := by
  rw [Real.closedBall_eq_Icc] at hx hy ⊢
  exact uIcc_subset_Icc hx hy

/-- The distance of two selected points is controlled by the length of the
ambient real ball, in the actual Lebesgue measure normalization. -/
theorem endpoint_distance_le_ball_measure {c r x y : ℝ}
    (hx : x ∈ closedBall c r) (hy : y ∈ closedBall c r) :
    ENNReal.ofReal (dist x y) ≤ volume (closedBall c r) := by
  calc
    ENNReal.ofReal (dist x y) = volume (uIcc x y) := by
      simp only [Real.volume_interval, Real.dist_eq, abs_sub_comm]
    _ ≤ volume (closedBall c r) :=
      measure_mono (unordered_interval_subset_closed_ball hx hy)

/-- One AC modulus bounds the total image measure of every finite disjoint
family of closed balls, by reducing each range to its attained extrema. -/
theorem finite_disjoint_ball_image_modulus {f : ℝ → ℝ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ {ι : Type} [Fintype ι] (c r : ι → ℝ),
      (∀ i, 0 ≤ r i) → (∀ i, closedBall (c i) (r i) ⊆ uIcc a b) →
      Pairwise (fun i j => Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j))) →
      (∑ i, volume (closedBall (c i) (r i))) < ENNReal.ofReal δ →
      (∑ i, volume (f '' closedBall (c i) (r i))) ≤ ENNReal.ofReal ε := by
  classical
  obtain ⟨δ, hδ, hcontrol⟩ := finite_family_modulus hf hε
  refine ⟨δ, hδ, ?_⟩
  intro ι _ c r hr hsub hdis hlength
  have hwitness (i : ι) := closed_ball_image_witness (hr i)
    (hf.continuousOn.mono (hsub i))
  choose x hx y hy himage using hwitness
  have hxy (i : ι) : x i ∈ uIcc a b ∧ y i ∈ uIcc a b :=
    ⟨hsub i (hx i), hsub i (hy i)⟩
  have hxyDis : Pairwise (fun i j => Disjoint (uIoc (x i) (y i))
      (uIoc (x j) (y j))) := by
    intro i j hij
    exact (hdis hij).mono
      (uIoc_subset_uIcc.trans (unordered_interval_subset_closed_ball (hx i) (hy i)))
      (uIoc_subset_uIcc.trans (unordered_interval_subset_closed_ball (hx j) (hy j)))
  have hxyLength : (∑ i, dist (x i) (y i)) < δ := by
    apply (ENNReal.ofReal_lt_ofReal_iff hδ).mp
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => dist_nonneg)]
    exact (Finset.sum_le_sum (fun i _ =>
      endpoint_distance_le_ball_measure (hx i) (hy i))).trans_lt hlength
  have houtput := hcontrol x y hxy hxyDis hxyLength
  calc
    (∑ i, volume (f '' closedBall (c i) (r i))) ≤
        ∑ i, ENNReal.ofReal (dist (f (x i)) (f (y i))) :=
      Finset.sum_le_sum fun i _ => himage i
    _ = ENNReal.ofReal (∑ i, dist (f (x i)) (f (y i))) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => dist_nonneg)]
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal houtput.le

end UV.AbsoluteContinuity

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Earlier source errors prevent the finite AC interval audit"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.AbsoluteContinuity.finite_family_modulus,
    `UV.AbsoluteContinuity.closed_ball_image_witness,
    `UV.AbsoluteContinuity.unordered_interval_subset_closed_ball,
    `UV.AbsoluteContinuity.endpoint_distance_le_ball_measure,
    `UV.AbsoluteContinuity.finite_disjoint_ball_image_modulus]
  for name in roots do
    unless env.contains name do throwError "Missing finite AC interval theorem {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.AbsoluteContinuity).isPrefixOf name ||
        name.toString.startsWith "_private.UV.CompletionAbsoluteContinuityIntervals"
      then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  let allowed : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in state.axioms do
    unless allowed.contains name do throwError "Unapproved finite AC interval axiom {name}"
  Lean.logInfo m!"Finite AC interval roots: {roots.size}"
  Lean.logInfo m!"Finite AC interval namespace declarations: {names.length}"
  Lean.logInfo m!"Finite AC interval transitive axioms: {state.axioms.toList}"
