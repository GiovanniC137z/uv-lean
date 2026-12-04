import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Entire finite-subset series with a summable product majorant.

These estimates apply to ordinary nuclear Fredholm expansions after their
principal minors have been bounded by products of rank-one norm products.
No determinant regularity or action identification is assumed here.
-/

noncomputable section
open Filter Set
open scoped Topology

namespace UV.ExpandedFredholm

variable {I : Type*}

/-- A finite collection of nonnegative subset products is bounded by the
exponential of the full summable one-label majorant. -/
theorem sum_products_le_exp (c : I → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hs : Summable c) (S : Finset (Finset I)) :
    ∑ t ∈ S, ∏ i ∈ t, c i ≤ Real.exp (∑' i, c i) := by
  classical
  let U := S.biUnion id
  have hsub : S ⊆ U.powerset := by
    intro t ht
    exact Finset.mem_powerset.mpr (fun i hi => Finset.mem_biUnion.mpr ⟨t, ht, hi⟩)
  calc
    _ ≤ ∑ t ∈ U.powerset, ∏ i ∈ t, c i :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun t _ _ => Finset.prod_nonneg fun i _ => hc i)
    _ = ∏ i ∈ U, (1 + c i) := U.prod_one_add.symm
    _ ≤ ∏ i ∈ U, Real.exp (c i) := Finset.prod_le_prod
      (fun i _ => by linarith [hc i])
      (fun i _ => by linarith [Real.add_one_le_exp (c i)])
    _ = Real.exp (∑ i ∈ U, c i) := (Real.exp_sum ..).symm
    _ ≤ _ := Real.exp_le_exp.mpr (hs.sum_le_tsum U fun i _ => hc i)

theorem products_summable (c : I → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hs : Summable c) : Summable (fun t : Finset I => ∏ i ∈ t, c i) := by
  classical
  exact summable_of_sum_le
    (fun t => Finset.prod_nonneg fun i _ => hc i)
    (fun S => sum_products_le_exp c hc hs S)

theorem products_tsum_le_exp (c : I → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hs : Summable c) :
    (∑' t : Finset I, ∏ i ∈ t, c i) ≤ Real.exp (∑' i, c i) :=
  (products_summable c hc hs).tsum_le_of_sum_le (sum_products_le_exp c hc hs)

/-- The scalar-coupled principal-minor series. -/
def couplingSeries (a : Finset I → ℂ) (z : ℂ) : ℂ :=
  ∑' t : Finset I, z ^ t.card * a t

theorem coupling_term_norm_le (a : Finset I → ℂ) (c : I → ℝ)
    (ha : ∀ t, ‖a t‖ ≤ ∏ i ∈ t, c i) {R : ℝ} (hR : 0 ≤ R)
    {z : ℂ} (hz : ‖z‖ ≤ R) (t : Finset I) :
    ‖z ^ t.card * a t‖ ≤ ∏ i ∈ t, (R * c i) := by
  classical
  rw [norm_mul, norm_pow, Finset.prod_mul_distrib, Finset.prod_const]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg z) hz _) (ha t)
    (norm_nonneg _) (pow_nonneg hR _)

theorem scaled_products_summable (c : I → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hs : Summable c) {R : ℝ} (hR : 0 ≤ R) :
    Summable (fun t : Finset I => ∏ i ∈ t, (R * c i)) :=
  products_summable (fun i => R * c i) (fun i => mul_nonneg hR (hc i))
    (hs.mul_left R)

theorem coupling_norm_summable (a : Finset I → ℂ) (c : I → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hs : Summable c)
    (ha : ∀ t, ‖a t‖ ≤ ∏ i ∈ t, c i) (z : ℂ) :
    Summable (fun t : Finset I => ‖z ^ t.card * a t‖) :=
  (scaled_products_summable c hc hs (norm_nonneg z)).of_nonneg_of_le
    (fun _ => norm_nonneg _)
    (fun t => coupling_term_norm_le a c ha (norm_nonneg z) le_rfl t)

theorem coupling_summable (a : Finset I → ℂ) (c : I → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hs : Summable c)
    (ha : ∀ t, ‖a t‖ ≤ ∏ i ∈ t, c i) (z : ℂ) :
    Summable (fun t : Finset I => z ^ t.card * a t) :=
  (coupling_norm_summable a c hc hs ha z).of_norm

/-- Uniform convergence on every set with a uniform scalar-norm bound. -/
theorem coupling_uniform_on_bounded (a : Finset I → ℂ) (c : I → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hs : Summable c)
    (ha : ∀ t, ‖a t‖ ≤ ∏ i ∈ t, c i)
    {K : Set ℂ} {R : ℝ} (hR : 0 ≤ R) (hK : ∀ z ∈ K, ‖z‖ ≤ R) :
    TendstoUniformlyOn
      (fun S : Finset (Finset I) => fun z => ∑ t ∈ S, z ^ t.card * a t)
      (couplingSeries a) atTop K :=
  tendstoUniformlyOn_tsum (scaled_products_summable c hc hs hR)
    (fun t z hz => coupling_term_norm_le a c ha hR (hK z hz) t)

theorem coupling_uniform_on_compact (a : Finset I → ℂ) (c : I → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hs : Summable c)
    (ha : ∀ t, ‖a t‖ ≤ ∏ i ∈ t, c i)
    {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun S : Finset (Finset I) => fun z => ∑ t ∈ S, z ^ t.card * a t)
      (couplingSeries a) atTop K := by
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  exact coupling_uniform_on_bounded a c hc hs ha (le_max_right R 0)
    (fun z hz => (hR z hz).trans (le_max_left R 0))

/-- Finite-index cutoffs exhaust every finite family of principal minors. -/
theorem powerset_tendsto_atTop :
    Tendsto (fun s : Finset I => s.powerset) atTop atTop := by
  classical
  refine tendsto_atTop.2 (fun S => eventually_atTop.2 ⟨S.biUnion id, ?_⟩)
  intro s hs t ht
  exact Finset.mem_powerset.mpr
    (fun i hi => hs (Finset.mem_biUnion.mpr ⟨t, ht, hi⟩))

/-- The actual finite-section sums converge uniformly on bounded coupling sets. -/
theorem coupling_sections_uniform_on_bounded (a : Finset I → ℂ) (c : I → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hs : Summable c)
    (ha : ∀ t, ‖a t‖ ≤ ∏ i ∈ t, c i)
    {K : Set ℂ} {R : ℝ} (hR : 0 ≤ R) (hK : ∀ z ∈ K, ‖z‖ ≤ R) :
    TendstoUniformlyOn
      (fun s : Finset I => fun z => ∑ t ∈ s.powerset, z ^ t.card * a t)
      (couplingSeries a) atTop K := by
  intro V hV
  exact (powerset_tendsto_atTop (I := I)).eventually
    (coupling_uniform_on_bounded a c hc hs ha hR hK V hV)

theorem coupling_sections_uniform_on_compact (a : Finset I → ℂ) (c : I → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hs : Summable c)
    (ha : ∀ t, ‖a t‖ ≤ ∏ i ∈ t, c i)
    {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun s : Finset I => fun z => ∑ t ∈ s.powerset, z ^ t.card * a t)
      (couplingSeries a) atTop K := by
  intro V hV
  exact (powerset_tendsto_atTop (I := I)).eventually
    (coupling_uniform_on_compact a c hc hs ha hK V hV)

/-- The full series is complex differentiable at every coupling. -/
theorem coupling_differentiable (a : Finset I → ℂ) (c : I → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hs : Summable c)
    (ha : ∀ t, ‖a t‖ ≤ ∏ i ∈ t, c i) :
    Differentiable ℂ (couplingSeries a) := by
  intro z
  let R : ℝ := ‖z‖ + 1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hd : DifferentiableOn ℂ (couplingSeries a) (Metric.ball 0 R) := by
    apply Complex.differentiableOn_tsum_of_summable_norm
      (scaled_products_summable c hc hs hR)
    · intro t
      exact ((differentiable_id.pow t.card).mul_const (a t)).differentiableOn
    · exact Metric.isOpen_ball
    · intro t w hw
      exact coupling_term_norm_le a c ha hR
        (le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hw)) t
  apply hd.differentiableAt (Metric.isOpen_ball.mem_nhds ?_)
  simp only [Metric.mem_ball, dist_zero_right]
  dsimp [R]
  linarith

theorem coupling_analyticAt (a : Finset I → ℂ) (c : I → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hs : Summable c)
    (ha : ∀ t, ‖a t‖ ≤ ∏ i ∈ t, c i) (z : ℂ) :
    AnalyticAt ℂ (couplingSeries a) z :=
  (coupling_differentiable a c hc hs ha).analyticAt z

/-- Exponential domination, uniform on every norm-bounded coupling set. -/
theorem coupling_norm_le_exp (a : Finset I → ℂ) (c : I → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hs : Summable c)
    (ha : ∀ t, ‖a t‖ ≤ ∏ i ∈ t, c i)
    {R : ℝ} (hR : 0 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖couplingSeries a z‖ ≤ Real.exp (R * ∑' i, c i) := by
  have hp := scaled_products_summable c hc hs hR
  calc
    _ ≤ ∑' t : Finset I, ∏ i ∈ t, (R * c i) :=
      tsum_of_norm_bounded hp.hasSum (fun t => coupling_term_norm_le a c ha hR hz t)
    _ ≤ Real.exp (∑' i, R * c i) :=
      products_tsum_le_exp (fun i => R * c i)
        (fun i => mul_nonneg hR (hc i)) (hs.mul_left R)
    _ = _ := by rw [tsum_mul_left]

theorem coupling_global_bound (a : Finset I → ℂ) (c : I → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hs : Summable c)
    (ha : ∀ t, ‖a t‖ ≤ ∏ i ∈ t, c i) (z : ℂ) :
    ‖couplingSeries a z‖ ≤ Real.exp (‖z‖ * ∑' i, c i) :=
  coupling_norm_le_exp a c hc hs ha (norm_nonneg z) le_rfl

/-- The same exponential bound holds for every finite partial sum. -/
theorem coupling_partial_sum_bound (a : Finset I → ℂ) (c : I → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hs : Summable c)
    (ha : ∀ t, ‖a t‖ ≤ ∏ i ∈ t, c i)
    {R : ℝ} (hR : 0 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R)
    (S : Finset (Finset I)) :
    ‖∑ t ∈ S, z ^ t.card * a t‖ ≤ Real.exp (R * ∑' i, c i) := by
  calc
    _ ≤ ∑ t ∈ S, ∏ i ∈ t, (R * c i) :=
      norm_sum_le_of_le S (fun t _ => coupling_term_norm_le a c ha hR hz t)
    _ ≤ Real.exp (∑' i, R * c i) :=
      sum_products_le_exp (fun i => R * c i)
        (fun i => mul_nonneg hR (hc i)) (hs.mul_left R) S
    _ = _ := by rw [tsum_mul_left]

theorem coupling_zero (a : Finset I → ℂ) : couplingSeries a 0 = a ∅ := by
  classical
  unfold couplingSeries
  rw [tsum_eq_single ∅]
  · simp
  · intro t ht
    have hn : t.card ≠ 0 := Nat.ne_of_gt
      (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr ht))
    simp [hn]

section Minors

variable {H : Type*} [DecidableEq I]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The actual signed Gram principal minor used in the ordinary Fredholm sum. -/
def nuclearMinor (v u : I → H) (t : Finset I) : ℂ :=
  Matrix.det (fun i j : t => -inner ℂ (v i) (u j))

/-- Every finite minor is an explicit scalar monomial. -/
theorem nuclear_minor_smul (v u : I → H) (z : ℂ) (t : Finset I) :
    nuclearMinor v (fun i => z • u i) t = z ^ t.card * nuclearMinor v u t := by
  unfold nuclearMinor
  have hM : (fun i j : t => -inner ℂ (v i) (z • u j)) =
      z • (fun i j : t => -inner ℂ (v i) (u j)) := by
    funext i j
    change -(inner ℂ (v i) (z • u j)) = z * (-inner ℂ (v i) (u j))
    rw [inner_smul_right, mul_neg]
  rw [hM, Matrix.det_smul, Fintype.card_coe]

end Minors

end UV.ExpandedFredholm
