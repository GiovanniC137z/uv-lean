import UV.CompletionAbsoluteContinuityIntervals
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Regular
import Lean.Util.CollectAxioms

/-!
The null-image property for the actual epsilon-delta definition of absolute
continuity.  Finite Besicovitch families cover every point, not merely almost
every point; thus applying the covering theorem to a null set does not lose
the set which needs to be controlled.
-/

noncomputable section

open Set MeasureTheory Metric Filter
open scoped BigOperators ENNReal Topology

namespace UV.AbsoluteContinuity

/-- A single AC modulus controls a countable disjoint family inside any open
cover with sufficiently small Lebesgue measure. -/
theorem countable_disjoint_ball_image_modulus {f : ℝ → ℝ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ {ι : Type} [Countable ι] (c r : ι → ℝ) (U : Set ℝ),
      (∀ i, 0 ≤ r i) → (∀ i, closedBall (c i) (r i) ⊆ uIcc a b) →
      (∀ i, closedBall (c i) (r i) ⊆ U) →
      Pairwise (fun i j => Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j))) →
      volume U < ENNReal.ofReal δ →
      volume (⋃ i, f '' closedBall (c i) (r i)) ≤ ENNReal.ofReal ε := by
  classical
  obtain ⟨δ, hδ, hfinite⟩ := finite_disjoint_ball_image_modulus hf hε
  refine ⟨δ, hδ, ?_⟩
  intro ι _ c r U hr hab hU hdis hmeasure
  apply (measure_iUnion_le _).trans
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro F
  have hlength : (∑ i : F, volume (closedBall (c i) (r i))) < ENNReal.ofReal δ := by
    rw [Finset.sum_coe_sort F (fun i => volume (closedBall (c i) (r i)))]
    calc
      (∑ i ∈ F, volume (closedBall (c i) (r i))) =
          volume (⋃ i ∈ F, closedBall (c i) (r i)) :=
        (measure_biUnion_finset (hdis.set_pairwise F)
          (fun _ _ => measurableSet_closedBall)).symm
      _ ≤ volume U := measure_mono (iUnion₂_subset fun i _ => hU i)
      _ < ENNReal.ofReal δ := hmeasure
  have hdisF : Pairwise (fun i j : F =>
      Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j))) := by
    intro i j hij
    exact hdis (Subtype.val_injective.ne hij)
  have h := hfinite (fun i : F => c i) (fun i : F => r i)
    (fun i => hr i) (fun i => hab i) hdisF hlength
  rwa [Finset.sum_coe_sort F (fun i => volume (f '' closedBall (c i) (r i)))] at h

/-- Absolute continuity sends every Lebesgue-null subset of the open interval
to a null set.  The source set need not be measurable. -/
theorem null_image_on_open_interval {f : ℝ → ℝ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) {s : Set ℝ}
    (hs : s ⊆ Ioo a b) (hs0 : volume s = 0) : volume (f '' s) = 0 := by
  classical
  obtain ⟨N, τ, hτ, hN⟩ := HasBesicovitchCovering.no_satelliteConfig (α := ℝ)
  apply le_antisymm ?_ (zero_le _)
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have hεR : 0 < (ε : ℝ) := hε
  let η : ℝ := (ε : ℝ) / (N + 1)
  have hη : 0 < η := div_pos hεR (by positivity)
  obtain ⟨δ, hδ, hcontrol⟩ := countable_disjoint_ball_image_modulus hf hη
  obtain ⟨U, hsU, hUopen, hUmeasure⟩ :=
    s.exists_isOpen_lt_of_lt (μ := volume) (ENNReal.ofReal δ)
      (by rw [hs0]; exact ENNReal.ofReal_pos.mpr hδ)
  have hball (x : s) : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
      closedBall (x : ℝ) r ⊆ U ∩ Ioo a b := by
    have hn : U ∩ Ioo a b ∈ 𝓝 (x : ℝ) :=
      (hUopen.inter isOpen_Ioo).mem_nhds ⟨hsU x.2, hs x.2⟩
    obtain ⟨r, hr, hrsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hn
    refine ⟨min r 1, lt_min hr zero_lt_one, min_le_right _ _, ?_⟩
    exact (closedBall_subset_closedBall (min_le_left _ _)).trans hrsub
  choose r hr hle hsub using hball
  let q : Besicovitch.BallPackage s ℝ :=
    { c := fun x => x
      r := r
      rpos := hr
      r_bound := 1
      r_le := hle }
  obtain ⟨J, hdis, hcover⟩ := Besicovitch.exist_disjoint_covering_families hτ hN q
  have hcount (i : Fin N) : (J i).Countable := by
    apply (hdis i).countable_of_nonempty_interior
    intro x _
    exact (nonempty_ball.mpr (hr x)).mono ball_subset_interior_closedBall
  let A : Fin N → Set ℝ := fun i =>
    ⋃ x : J i, f '' closedBall (q.c x.1) (q.r x.1)
  have hA (i : Fin N) : volume (A i) ≤ ENNReal.ofReal η := by
    letI : Countable (J i) := (hcount i).to_subtype
    apply hcontrol (fun x : J i => q.c x.1) (fun x : J i => q.r x.1) U
    · intro x
      exact (hr x.1).le
    · intro x z hz
      exact Icc_subset_uIcc (Ioo_subset_Icc_self ((hsub x.1 hz).2))
    · intro x z hz
      exact (hsub x.1 hz).1
    · intro x y hxy
      exact hdis i x.2 y.2 (Subtype.val_injective.ne hxy)
    · exact hUmeasure
  have himage : f '' s ⊆ ⋃ i, A i := by
    rintro z ⟨x, hx, rfl⟩
    have hxrange : x ∈ Set.range q.c := ⟨⟨x, hx⟩, rfl⟩
    obtain ⟨i, y, hy, hxy⟩ := (by
      simpa only [mem_iUnion, exists_prop] using hcover hxrange :
      ∃ (i : Fin N) (y : s), y ∈ J i ∧ x ∈ ball (q.c y) (q.r y))
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr
      ⟨⟨y, hy⟩, ⟨x, ball_subset_closedBall hxy, rfl⟩⟩⟩
  have hηsum : (N : ℝ) * η ≤ (ε : ℝ) := by
    calc
      (N : ℝ) * η ≤ (N + 1 : ℝ) * η :=
        mul_le_mul_of_nonneg_right (by linarith) hη.le
      _ = (ε : ℝ) := by
        dsimp [η]
        field_simp [show (N + 1 : ℝ) ≠ 0 by positivity]
  calc
    volume (f '' s) ≤ volume (⋃ i, A i) := measure_mono himage
    _ ≤ ∑ i, volume (A i) := measure_iUnion_fintype_le volume A
    _ ≤ ∑ _i : Fin N, ENNReal.ofReal η := Finset.sum_le_sum fun i _ => hA i
    _ = ENNReal.ofReal ((N : ℝ) * η) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hη.le)]
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_le_ofReal hηsum
    _ = 0 + (ε : ℝ≥0∞) := by simp

/-- The two interval endpoints contribute a finite null image. -/
theorem null_image_on_closed_interval {f : ℝ → ℝ} {a b : ℝ} (_hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b) {s : Set ℝ}
    (hs : s ⊆ Icc a b) (hs0 : volume s = 0) : volume (f '' s) = 0 := by
  let t : Set ℝ := s ∩ Ioo a b
  have ht0 : volume (f '' t) = 0 := null_image_on_open_interval hf inter_subset_right
    (measure_mono_null inter_subset_left hs0)
  have hscover : s ⊆ t ∪ ({a, b} : Set ℝ) := by
    intro x hx
    by_cases hxa : x = a
    · exact Or.inr (Or.inl hxa)
    by_cases hxb : x = b
    · exact Or.inr (Or.inr hxb)
    exact Or.inl ⟨hx, lt_of_le_of_ne (hs hx).1 (Ne.symm hxa),
      lt_of_le_of_ne (hs hx).2 hxb⟩
  have hend : volume (f '' ({a, b} : Set ℝ)) = 0 := (((Set.finite_singleton b).insert a).image f).measure_zero _
  apply le_antisymm ?_ (zero_le _)
  calc
    volume (f '' s) ≤ volume (f '' (t ∪ ({a, b} : Set ℝ))) :=
      measure_mono (image_mono hscover)
    _ ≤ volume (f '' t) + volume (f '' ({a, b} : Set ℝ)) := by
      rw [image_union]
      exact measure_union_le _ _
    _ = 0 := by rw [ht0, hend, add_zero]

/-- Null-image property for the original unordered-interval AC predicate. -/
theorem null_image {f : ℝ → ℝ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) {s : Set ℝ}
    (hs : s ⊆ uIcc a b) (hs0 : volume s = 0) : volume (f '' s) = 0 := by
  rcases le_total a b with hab | hba
  · exact null_image_on_closed_interval hab hf (by simpa only [uIcc_of_le hab] using hs) hs0
  · exact null_image_on_closed_interval hba hf.symm
      (by simpa only [uIcc_of_ge hba] using hs) hs0

end UV.AbsoluteContinuity

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Earlier source errors prevent the AC null-image audit"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.AbsoluteContinuity.countable_disjoint_ball_image_modulus,
    `UV.AbsoluteContinuity.null_image_on_open_interval,
    `UV.AbsoluteContinuity.null_image_on_closed_interval,
    `UV.AbsoluteContinuity.null_image]
  for name in roots do
    unless env.contains name do throwError "Missing AC null-image theorem {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.AbsoluteContinuity).isPrefixOf name ||
        name.toString.startsWith "_private.UV.CompletionAbsoluteContinuity"
      then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  let allowed : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in state.axioms do
    unless allowed.contains name do throwError "Unapproved AC null-image axiom {name}"
  Lean.logInfo m!"AC null-image roots: {roots.size}"
  Lean.logInfo m!"AC null-image namespace declarations: {names.length}"
  Lean.logInfo m!"AC null-image transitive axioms: {state.axioms.toList}"
