import UV.EditionNormalResolvent
import Mathlib.Tactic.Ring

/-! The Hilbert–Schmidt limit by finite column tests and the two ideal
bounds. The basis may be uncountable. Both shifted and unshifted
momenta tend to infinity on the original real plane. -/
noncomputable section
namespace UV.NormalLoop
open Filter Set ContinuousLinearMap UV.ExpandedHilbertSchmidt
open scoped Topology ComplexInnerProductSpace
variable {H E ι α : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup E]
variable {C : E → (H →L[ℂ] H)} (N : Normal C) (b : HilbertBasis ι ℂ H)
  (T : H →L[ℂ] H) (ht : Summable (fun i => ‖T (b i)‖^2))
  {l : Filter α} {k p : α → E}

include N in
theorem both (hk : Tendsto (fun i => ‖k i‖) l atTop)
    (hp : Tendsto (fun i => ‖p i‖) l atTop) (x : H) :
    Tendsto (fun i => root C (k i) (T (root C (p i) x))) l (𝓝 (T x)) := by
  have hy := T.continuous.continuousAt.tendsto.comp (root_strong N hp x)
  have hx := root_strong N hk (T x)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (show Tendsto (fun i => ‖T (root C (p i) x)-T x‖ + ‖root C (k i) (T x)-T x‖) l (𝓝 0)
      from by simpa only [zero_add,Function.comp_def] using
        (tendsto_iff_norm_sub_tendsto_zero.mp hy).add (tendsto_iff_norm_sub_tendsto_zero.mp hx))
  filter_upwards [hk.eventually (eventually_gt_atTop 0)] with i hi
  apply (norm_sub_le_norm_sub_add_norm_sub _ (root C (k i) (T x)) _).trans
  rw [←map_sub]
  exact (add_le_add_right
    ((le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (root_bound N hi))) _)

include ht in
theorem cols (A B : H →L[ℂ] H) :
    Summable (fun j => ‖A (T (B (b j)))‖^2) ∧
    (∑' j, ‖A (T (B (b j)))‖^2) ≤ ‖A‖^2 * (‖B‖^2 * ∑' j,‖T (b j)‖^2) := by
  have h := right_comp_columns_bound b T B ht
  have a := left_comp_columns_bound b A (T.comp B) h.1
  exact ⟨a.1,a.2.trans (mul_le_mul_of_nonneg_left h.2 (sq_nonneg _))⟩

include N ht in
theorem columns_limit (hk : Tendsto (fun i => ‖k i‖) l atTop)
    (hp : Tendsto (fun i => ‖p i‖) l atTop) :
    Tendsto (fun i => ∑' j, ‖root C (k i) (T (root C (p i) (b j)))‖^2)
      l (𝓝 (∑' j, ‖T (b j)‖^2)) := by
  apply tendsto_order.mpr
  constructor
  · intro r hr
    obtain ⟨s,hs⟩ := ((tendsto_order.mp ht.hasSum).1 r hr).exists
    have h := tendsto_finset_sum s (fun j _ => (both N T hk hp (b j)).norm.pow 2)
    filter_upwards [(tendsto_order.mp h).1 r hs] with i hi
    exact hi.trans_le ((cols b T ht _ _).1.sum_le_tsum s (fun j _ => sq_nonneg _))
  · intro r hr
    filter_upwards [hk.eventually (eventually_gt_atTop 0),
      hp.eventually (eventually_gt_atTop 0)] with i hi hi'
    refine lt_of_le_of_lt ((cols b T ht _ _).2.trans ?_) hr
    have h₀ : 0 ≤ ∑' j,‖T (b j)‖^2 := tsum_nonneg fun j => sq_nonneg _
    apply (mul_le_of_le_one_left (mul_nonneg (sq_nonneg _) h₀)
      (pow_le_one₀ (norm_nonneg _) (root_bound N hi))).trans
    exact mul_le_of_le_one_left h₀ (pow_le_one₀ (norm_nonneg _) (root_bound N hi'))

theorem shift (q : E) (hk : Tendsto (fun i => ‖k i‖) l atTop) :
    Tendsto (fun i => ‖k i + q‖) l atTop ∧
    Tendsto (fun i => ‖k i‖ / ‖k i+q‖) l (𝓝 1) := by
  have e (i : α) : |‖k i + q‖ - ‖k i‖| ≤ ‖q‖ := by
    simpa using abs_norm_sub_norm_le (k i + q) (k i)
  have h : Tendsto (fun i => ‖k i + q‖) l atTop := by
    apply tendsto_atTop.mpr
    intro r
    filter_upwards [hk.eventually (eventually_ge_atTop (r+‖q‖))] with i hi
    linarith [(abs_le.mp (e i)).1]
  refine ⟨h, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (h.const_div_atTop ‖q‖)
  filter_upwards [h.eventually (eventually_gt_atTop 0)] with i hi
  rw [div_sub_one hi.ne',Real.norm_eq_abs,abs_div,abs_of_pos hi,abs_sub_comm]
  exact div_le_div_of_nonneg_right (e i) hi.le

include N ht in
theorem tail (q : E) (hk : Tendsto (fun i => ‖k i‖) l atTop) (hn : T ≠ 0) :
    Tendsto (fun i => ‖k i‖^4 * ∑' j, ‖CFC.sqrt (C (k i))
      (T (CFC.sqrt (C (k i + q)) (b j)))‖^2)
      l (𝓝 (∑' j,‖T (b j)‖^2)) ∧ 0 < ∑' j,‖T (b j)‖^2 := by
  obtain ⟨h,h'⟩ := shift q hk
  constructor
  · have hs := (h'.pow 2).mul (columns_limit N b T ht hk (p:=fun i => k i + q) h)
    rw [one_pow,one_mul] at hs
    apply hs.congr'
    filter_upwards [h.eventually (eventually_gt_atTop 0)] with i hi
    rw [←tsum_mul_left,←tsum_mul_left]
    apply tsum_congr
    intro j
    simp only [root,smul_apply,T.map_smul_of_tower,(CFC.sqrt (C (k i))).map_smul_of_tower,
      norm_smul,Real.norm_of_nonneg (norm_nonneg _)]
    field_simp
  · have hp : ∃ j, T (b j) ≠ 0 := by
      by_contra! e
      apply hn
      ext x
      have hx : HasSum (fun _ : ι => (0:H)) (T x) := by
        simpa only [map_smul,e,smul_zero] using (b.hasSum_repr x).mapL T
      exact hx.unique hasSum_zero
    obtain ⟨j,hj⟩ := hp
    exact (sq_pos_of_pos (norm_pos_iff.mpr hj)).trans_le
      (ht.le_tsum j (fun _ _ => sq_nonneg _))

end UV.NormalLoop
