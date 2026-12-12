import UV.SpinGapOrder

/-! From order of real heat operators to squared Hilbert–Schmidt columns.
A countable dense family of coefficient vectors makes the a.e. estimate
simultaneous. This does not postulate pointwise eigenfunction expansions
for the spin operator. -/

noncomputable section
open Real Set Filter MeasureTheory
open UV.CollarEigenmode UV.ExpandedRadialOperator
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped ContDiff Topology

namespace UV.SpinGap
open scoped InnerProductSpace

theorem heat_vector_bound {ι : Type*} {c t : ℝ} (hc : 0 < c)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i) (ht : 0 < t)
    {V : ℝ → ℝ} (hV : ContDiffOn ℝ ∞ V (Ioo 0 1))
    (hm : ∀ r ∈ Ioo (0:ℝ) 1, potential (3*c) r ≤ V r)
    {H : ℝ → RealRadialL2 →L[ℝ] RealRadialL2} (hH : FriedrichsHeat V H)
    (f : RealRadialL2) :
    ∀ᵐ r ∂radialMeasure, (H t f r)^2 ≤ spectralHeatDiagonal c b e (2*t) r * ‖f‖^2 := by
  let g : RealRadialL2 := (Lp.memLp f).norm.toLp _
  have hg : ∀ᵐ r ∂radialMeasure, g r = |f r| := by
    simpa only [Real.norm_eq_abs] using ((Lp.memLp f).norm.coeFn_toLp)
  have hp : nonnegativeRadial g := hg.mono fun _ h => h.symm ▸ abs_nonneg _
  have hj : nonnegativeRadial (g+f) := by
    filter_upwards [hg,Lp.coeFn_add g f] with r h h'
    rw [h',Pi.add_apply,h]
    linarith [neg_le_abs (f r)]
  have hk : nonnegativeRadial (g-f) := by
    filter_upwards [hg,Lp.coeFn_sub g f] with r h h'
    rw [h',Pi.sub_apply,h]
    exact sub_nonneg.mpr (le_abs_self _)
  have hnorm : ‖complexEmbed g‖^2 = ‖f‖^2 := by
    rw [Lp.norm_def,Lp.norm_def]
    congr 2
    apply eLpNorm_congr_norm_ae
    filter_upwards [complexEmbed_coe g,hg] with r hx hy
    simp [hx,hy]
  let T := realRadialHeat hc b e he t
  have h₁ := (heat_domination hc b e he ht hV hm hH (g+f) hj).1
  have h₂ := (heat_domination hc b e he ht hV hm hH (g-f) hk).1
  have h₃ := (heat_domination hc b e he ht hV hm hH g hp).2
  rw [map_add] at h₁
  rw [map_sub] at h₂
  have h₄ := complexRadialHeat_coe hc b e he ht (complexEmbed g)
  rw [complexRadialHeat_complexEmbed] at h₄
  filter_upwards [h₁,h₂,h₃,h₄,complexEmbed_coe (T g),Lp.coeFn_sub (T g) (H t g),
      Lp.coeFn_add (H t g) (H t f),Lp.coeFn_sub (H t g) (H t f)]
    with r h1 h2 h3 h4 h5 h6 h7 h8
  rw [h7,Pi.add_apply] at h1
  rw [h8,Pi.sub_apply] at h2
  change 0 ≤ (T g-H t g) r at h3
  rw [h6,Pi.sub_apply] at h3
  have hgf : |H t f r| ≤ T g r := abs_le.mpr ⟨by linarith,by linarith⟩
  have hgf' : |H t f r| ≤ ‖⟪complexHeatRow hc b e he ht r, complexEmbed g⟫_ℂ‖ := by
    rw [←h4,show complexEmbed (realRadialHeat hc b e he t g) r = _ from h5,
      Complex.norm_real,Real.norm_eq_abs]
    exact hgf.trans (le_abs_self _)
  have hb := pow_le_pow_left₀ (abs_nonneg _) (hgf'.trans (norm_inner_le_norm ..)) 2
  rw [sq_abs,mul_pow,complexHeatRow_norm_sq,hnorm] at hb
  exact hb

theorem finite_linear_combination {ι : Type*} (v : ι → RealRadialL2)
    (a : ι → ℝ) (s : Finset ι) :
    ∀ᵐ r ∂radialMeasure, (∑ i ∈ s, a i • v i : RealRadialL2) r = ∑ i ∈ s, a i * v i r := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 radialMeasure] with r hr
    rw [Finset.sum_empty,Finset.sum_empty];exact hr
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [ih,Lp.coeFn_smul (a i) (v i),Lp.coeFn_add (a i • v i)
      (∑ j ∈ s, a j • v j)] with r h₁ h₂ h₃
    rw [Finset.sum_insert hi,h₃,Pi.add_apply,h₁,h₂,Pi.smul_apply,smul_eq_mul]

theorem finite_column_bound {ι : Type*} [Countable ι] (b : HilbertBasis ι ℝ RealRadialL2)
    (T : RealRadialL2 →L[ℝ] RealRadialL2) (D : ℝ → ℝ)
    (hn : ∀ r, 0 ≤ D r) (hb : ∀ f : RealRadialL2, ∀ᵐ r ∂radialMeasure, (T f r)^2 ≤ D r*‖f‖^2)
    (s : Finset ι) :
    ∀ᵐ r ∂radialMeasure, (∑ i ∈ s, (T (b i) r)^2) ≤ D r := by
  have bound (a : ι → ℝ) : ∀ᵐ r ∂radialMeasure,
      (∑ i ∈ s, a i * T (b i) r)^2 ≤ D r * ∑ i ∈ s, (a i)^2 := by
    have h := hb (∑ i ∈ s, a i • b i)
    rw [map_sum,←real_inner_self_eq_norm_sq,b.orthonormal.inner_sum] at h
    simp only [map_smul,starRingEnd_apply,star_trivial] at h
    filter_upwards [h,finite_linear_combination (fun i => T (b i)) a s] with r hx hy
    rw [hy] at hx
    simpa only [sq] using hx
  let a := TopologicalSpace.denseSeq (ι → ℝ)
  filter_upwards [ae_all_iff.mpr (fun n => bound (a n))] with r hr
  let v := fun i => T (b i) r
  let S := {x : ι → ℝ | (∑ i ∈ s, x i * v i)^2 ≤ D r * ∑ i ∈ s, (x i)^2}
  have hS : IsClosed S := isClosed_le (by fun_prop) (by fun_prop)
  have hv : v ∈ S := by
    apply hS.closure_eq ▸ show v ∈ closure S from ?_
    apply closure_mono _ (TopologicalSpace.denseRange_denseSeq _ v)
    rintro _ ⟨n,rfl⟩
    exact hr n
  change (∑ i ∈ s, v i * v i)^2 ≤ D r * ∑ i ∈ s, (v i)^2 at hv
  simp only [←sq] at hv
  by_cases hz : (∑ i ∈ s, (v i)^2) = 0
  · change (∑ i ∈ s, (v i)^2) ≤ D r
    exact hz.le.trans (hn r)
  have hp := (Finset.sum_nonneg (s:=s) fun i _ => sq_nonneg (v i)).lt_of_ne (Ne.symm hz)
  exact le_of_mul_le_mul_right (by rw [←sq]; exact hv) hp

end UV.SpinGap
