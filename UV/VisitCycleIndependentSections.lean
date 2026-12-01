import UV.VisitCycleTwoSlot
import UV.ContinueTwoBandFredholmLimit

/-! Independent cutoffs for a rectangular nuclear arrow and a bounded return. -/
noncomputable section
namespace UV.VisitCycle
open Filter UV.SectorPlane
open scoped Topology ComplexInnerProductSpace
variable {H G I J K F : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

omit [CompleteSpace H] [CompleteSpace G] in
/-- Compressing a nuclear arrow between finite lists of test vectors gives
the ordinary Fredholm expansion over its rank-one labels. -/
private theorem channel_det [DecidableEq I] [Fintype F] [DecidableEq F]
    (g : F → G) (h : F → H) (u : I → H) (v : I → G) {T : H →L[ℂ] G}
    (series : HasSum (fun i => (innerSL ℂ (u i)).smulRight (v i)) T)
    (w : I → H) (hw : ∀ i, w i = ∑ j, ⟪g j,v i⟫ • h j)
    (cost : Summable (fun i => ‖u i‖*‖w i‖)) :
    (1 - Matrix.of (fun i j => ⟪g i,T (h j)⟫)).det = schurNuclearDet u w := by
  let L := fun (t : Finset I) => Matrix.of (fun (i : F) (j : t) => ⟪g i,v j⟫)
  let R := fun (t : Finset I) => Matrix.of (fun (i : t) (j : F) => ⟪u i,h j⟫)
  have limit : Tendsto (fun t => L t * R t) atTop (𝓝 (Matrix.of (fun i j => ⟪g i,T (h j)⟫))) := by
    apply tendsto_pi_nhds.mpr; intro i
    apply tendsto_pi_nhds.mpr; intro j
    have e := ((ContinuousLinearMap.apply ℂ G (h j)).hasSum series).mapL (innerSL ℂ (g i))
    change Tendsto _ atTop _ at e
    apply e.congr; intro t
    change _ = ∑ k : t, ⟪g i,v k⟫*⟪u k,h j⟫
    rw [Finset.sum_coe_sort t (fun k => ⟪g i,v k⟫*⟪u k,h j⟫)]
    simp [mul_comm]
  have finite (t : Finset I) : (1-L t*R t).det =
      ∑ s ∈ t.powerset, Matrix.det (fun i j : s => -⟪u i,w j⟫) := by
    rw [Matrix.det_one_sub_mul_comm]
    have eq : 1-R t*L t = (1 + Matrix.of (fun i j : t => -⟪u i,w j⟫)) := by
      rw [sub_eq_add_neg]
      congr 1
      ext i j
      simp [L,R,Matrix.mul_apply,hw,inner_sum,inner_smul_right,mul_comm]
    rw [eq,schur_cut_minor_sum t (fun i j => -⟪u i,w j⟫)]
  have minors := schur_nuclear_minor_summable u (fun i => -w i) (by simpa using cost)
  simp only [inner_neg_right] at minors
  have s := minors.of_norm.hasSum
  change Tendsto _ atTop _ at s
  apply tendsto_nhds_unique ((continuous_id.matrix_det.continuousAt.tendsto).comp (tendsto_const_nhds.sub limit))
  exact (s.comp tendsto_finset_powerset_atTop_atTop).congr (fun t => (finite t).symm)

omit [CompleteSpace H] [InnerProductSpace ℂ G] [CompleteSpace G] in
private theorem varying_return_det [DecidableEq I] {N : Type*} {l : Filter N}
    (u : I → H) (v : I → G) (w : N → I → H) (w₀ : I → H) (C : ℝ)
    (cost : Summable (fun i => ‖u i‖*‖v i‖))
    (bound : ∀ n i, ‖w n i‖ ≤ C*‖v i‖)
    (strong : ∀ i, Tendsto (fun n => w n i) l (𝓝 (w₀ i))) (hc : 0 ≤ C) :
    Tendsto (fun n => schurNuclearDet u (w n)) l (𝓝 (schurNuclearDet u w₀)) := by
  have major := schur_finset_product_summable _ (fun i => mul_nonneg hc (mul_nonneg (norm_nonneg _) (norm_nonneg _))) (cost.mul_left C)
  apply tendsto_tsum_of_dominated_convergence major
  · intro t
    apply continuous_id.matrix_det.continuousAt.tendsto.comp
    exact tendsto_pi_nhds.mpr fun (i : t) => tendsto_pi_nhds.mpr fun (j : t) =>
      (tendsto_const_nhds.inner (𝕜:=ℂ) (strong j)).neg
  · apply Eventually.of_forall; intro n t
    have h := schur_mixed_gram_bound (fun i : t => u i) (fun j : t => -w n j)
    simp only [inner_neg_right,norm_neg] at h
    apply h.trans
    rw [Finset.prod_coe_sort t (fun i => ‖u i‖*‖w n i‖)]
    exact Finset.prod_le_prod (fun _ _ => by positivity) fun i _ =>
      (mul_le_mul_of_nonneg_left (bound n i) (norm_nonneg _)).trans_eq (mul_left_comm ..)

omit [CompleteSpace H] [CompleteSpace G] in
/-- Compress the already composed return on one slot. The ordinary
Fredholm expansion exists at all couplings, including its possible zeros. -/
theorem rectangular_composed_sections [DecidableEq I] [DecidableEq J]
    (b : HilbertBasis J ℂ G) (u : I → H) (v : I → G)
    {T : H →L[ℂ] G} (S : G →L[ℂ] H)
    (cost : Summable (fun i => ‖u i‖*‖v i‖))
    (series : HasSum (fun i => (innerSL ℂ (u i)).smulRight (v i)) T) :
    Tendsto (fun s : Finset J => (1-schurSection b s (T.comp S)).det)
      atTop (𝓝 (schurNuclearDet u (fun i => S (v i)))) := by
  let w (s : Finset J) (i : I) := S (schurProject b s (v i))
  have bound (s i) : ‖w s i‖ ≤ ‖S‖*‖v i‖ :=
    (S.le_opNorm _).trans (mul_le_mul_of_nonneg_left (schur_project_le ..) (norm_nonneg _))
  have lim := varying_return_det u v w _ ‖S‖ cost bound
    (fun i => S.continuous.continuousAt.tendsto.comp (schur_project_tendsto b (v i))) (norm_nonneg _)
  apply lim.congr
  intro s
  apply Eq.symm
  apply channel_det (fun j : s => b j) (fun j => S (b j)) u v series
  · intro i; simp [w,schurProject,schurWrite,schurRead,map_sum]
  · exact (cost.mul_left ‖S‖).of_nonneg_of_le (fun _ => by positivity) fun i =>
      (mul_le_mul_of_nonneg_left (bound s i) (norm_nonneg _)).trans_eq (mul_left_comm ..)

/-- On the contraction chart the absolutely convergent expansion agrees
with the nonzero exponential of the trace-log series. -/
theorem rectangular_fredholm_eq_pivot [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (b : HilbertBasis J ℂ G) (d : HilbertBasis K ℂ H)
    (u : I → H) (v : I → G) {T : H →L[ℂ] G} (S : G →L[ℂ] H)
    (cost : Summable (fun i => ‖u i‖*‖v i‖))
    (series : HasSum (fun i => (innerSL ℂ (u i)).smulRight (v i)) T)
    (chart : ‖T‖*‖S‖ < 1) :
    schurNuclearDet u (fun i => S (v i)) = pivotDet b (T.comp S) ∧
    schurNuclearDet u (fun i => S (v i)) ≠ 0 := by
  have ex := rectangular_pivot_exchange b d u v S cost series chart
  have eq := tendsto_nhds_unique (rectangular_composed_sections b u v S cost series) ex.2.2.1
  exact ⟨eq,eq.trans_ne ex.2.1⟩

private def cutMap (d : HilbertBasis K ℂ H) (t : Finset K) : H →L[ℂ] H :=
  ∑ j : t, (innerSL ℂ (d j)).smulRight (d j)

omit [CompleteSpace H] in
private theorem cut_apply (d : HilbertBasis K ℂ H) (t : Finset K) (x : H) :
    cutMap d t x = schurProject d t x := by
  simp [cutMap,schurProject,schurWrite,schurRead]

omit [CompleteSpace H] [CompleteSpace G] in
/-- Cut both physical slot spaces independently before composing the arrows.
At arbitrary coupling, the ordinary section determinants in either order
converge to the same absolutely convergent Fredholm expansion. -/
theorem rectangular_independent_sections [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (b : HilbertBasis J ℂ G) (d : HilbertBasis K ℂ H)
    (u : I → H) (v : I → G) {T : H →L[ℂ] G} (S : G →L[ℂ] H)
    (cost : Summable (fun i => ‖u i‖*‖v i‖))
    (series : HasSum (fun i => (innerSL ℂ (u i)).smulRight (v i)) T) :
    let Z := schurNuclearDet u (fun i => S (v i))
    Tendsto (fun p : Finset J × Finset K =>
      (1-schurBetween b d p.1 p.2 T * schurBetween d b p.2 p.1 S).det) atTop (𝓝 Z) ∧
    Tendsto (fun p : Finset J × Finset K =>
      (1-schurBetween d b p.2 p.1 S * schurBetween b d p.1 p.2 T).det) atTop (𝓝 Z) := by
  intro Z
  let W (p : Finset J × Finset K) (i : I) := cutMap d p.2 (S (schurProject b p.1 (v i)))
  have bound (p i) : ‖W p i‖ ≤ ‖S‖*‖v i‖ := by
    unfold W; rw [cut_apply]
    exact (schur_project_le ..).trans ((S.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (schur_project_le ..) (norm_nonneg S)))
  have hs : Tendsto (fun p : Finset J × Finset K => p.1) atTop atTop := by
    rw [←prod_atTop_atTop_eq]; exact tendsto_fst
  have ht : Tendsto (fun p : Finset J × Finset K => p.2) atTop atTop := by
    rw [←prod_atTop_atTop_eq]; exact tendsto_snd
  have strong (i) : Tendsto (fun p => W p i) atTop (𝓝 (S (v i))) := by
    simp only [W,cut_apply]
    exact UV.WilsonSoft.schur_project_tendsto_filter d ht
      (S.continuous.continuousAt.tendsto.comp ((schur_project_tendsto b (v i)).comp hs))
  have lim := varying_return_det u v W _ ‖S‖ cost bound strong (norm_nonneg _)
  have eq (p : Finset J × Finset K) :
      (1-schurBetween b d p.1 p.2 T * schurBetween d b p.2 p.1 S).det = schurNuclearDet u (W p) := by
    let h (j : p.1) := cutMap d p.2 (S (b j))
    have hw (i) : W p i = ∑ j : p.1, ⟪b j,v i⟫ • h j := by
      simp [W,schurProject,schurWrite,schurRead,h,map_sum]
    have hc : Summable (fun i => ‖u i‖*‖W p i‖) := (cost.mul_left ‖S‖).of_nonneg_of_le
      (fun _ => by positivity) fun i => (mul_le_mul_of_nonneg_left (bound p i) (norm_nonneg _)).trans_eq (mul_left_comm ..)
    have e := channel_det (fun j : p.1 => b j) h u v series (W p) hw hc
    convert e using 2
    congr 1
    ext i j
    simp [schurBetween,Matrix.mul_apply,h,cut_apply,schurProject,schurWrite,schurRead,map_sum,
      inner_sum,inner_smul_right,mul_comm]
  exact ⟨lim.congr (fun p => (eq p).symm),lim.congr (fun p => (eq p).symm.trans (Matrix.det_one_sub_mul_comm _ _))⟩

end UV.VisitCycle
