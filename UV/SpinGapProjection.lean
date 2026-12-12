import UV.SpinGapGraph
import UV.SpinGapRows
import UV.ContinueCollarHilbertSchmidtCompact

/-! The unit resolvent is a positive compact compression of the
orthogonal projection onto the completed form graph. The elementary
one-dimensional evaluation estimate on the original core passes to
the closure, yielding compactness through finite sums of columns. -/

noncomputable section
open Real Set Filter MeasureTheory
open UV.CollarEigenmode UV.ExpandedRadialOperator
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped ContDiff Topology

namespace UV.SpinGap
open scoped InnerProductSpace
namespace Potential

variable (p : Potential)

def includeState : RealRadialL2 →L[ℝ] State where
  toFun f := WithLp.toLp 2 (f,0)
  map_add' x y := by simp [← WithLp.toLp_add]
  map_smul' a x := by simp [← WithLp.toLp_smul]
  cont := (WithLp.prod_continuous_toLp 2 _ _).comp
    (continuous_id.prodMk continuous_const)

def first : State →L[ℝ] RealRadialL2 where
  toFun x := x.fst
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _)

def second : State →L[ℝ] Pair where
  toFun x := x.snd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _)

def proj := p.graph.starProjection.comp includeState

def resolvent := first.comp p.proj

theorem proj_mem (f : RealRadialL2) : p.proj f ∈ p.graph :=
  p.graph.starProjection_apply_mem _

theorem proj_bound (f : RealRadialL2) : ‖p.proj f‖ ≤ ‖f‖ := by
  have h := p.graph.norm_starProjection_apply_le (includeState f)
  have he : ‖includeState f‖ = ‖f‖ := by
    change ‖WithLp.toLp 2 (f,(0:Pair))‖ = _
    simp
  exact h.trans_eq he

theorem proj_inner (f : RealRadialL2) {x : State} (hx : x ∈ p.graph) :
    ⟪p.proj f,x⟫_ℝ = ⟪f,x.fst⟫_ℝ := by
  have h := Submodule.starProjection_inner_eq_zero (includeState f) x hx
  rw [inner_sub_left,sub_eq_zero] at h
  apply h.symm.trans
  rw [WithLp.prod_inner_apply]
  change ⟪f,x.fst⟫_ℝ + ⟪(0:Pair),x.snd⟫_ℝ = _
  simp

theorem proj_norm_sq (f : RealRadialL2) : ‖p.proj f‖^2 = ⟪f,p.resolvent f⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq]
  exact p.proj_inner f (p.proj_mem f)

theorem resolvent_symmetric : p.resolvent.toLinearMap.IsSymmetric := by
  intro f g
  change ⟪(p.proj f).fst,g⟫_ℝ = ⟪f,(p.proj g).fst⟫_ℝ
  rw [real_inner_comm,←p.proj_inner g (p.proj_mem f),←p.proj_inner f (p.proj_mem g),
    real_inner_comm]

theorem resolvent_positive (f : RealRadialL2) (hf : f ≠ 0) : 0 < ⟪f,p.resolvent f⟫_ℝ := by
  rw [←p.proj_norm_sq]
  apply sq_pos_of_pos
  apply norm_pos_iff.mpr
  intro he
  apply hf
  change f ∈ (⊥ : Submodule ℝ RealRadialL2)
  rw [←radialTestRange_orthogonal_eq_bot]
  rintro _ ⟨u,rfl⟩
  have h := p.proj_inner f (p.lift_mem u)
  rw [he,inner_zero_left] at h
  rw [real_inner_comm]
  exact h.symm

theorem resolvent_eval (f : RealRadialL2) :
    ∀ᵐ r ∂radialMeasure, (p.resolvent f r)^2 ≤ 1 * ‖f‖^2 := by
  obtain ⟨u,hu⟩ := p.approx (p.proj_mem f)
  have ht := first.continuous.continuousAt.tendsto.comp hu
  obtain ⟨s,hs,h⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  filter_upwards [h,ae_all_iff.mpr (fun n => radialTestEmbedding_coe (u n)),
    ae_restrict_mem (s:=Ioc (0:ℝ) 1) measurableSet_Ioc] with r hr hrep hx
  rw [one_mul]
  refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) (p.proj_bound f) 2)
  apply le_of_tendsto_of_tendsto (hr.pow 2) ((hu.norm.pow 2).comp hs.tendsto_atTop)
  apply Eventually.of_forall
  intro n
  change (radialTestEmbedding (u (s n)) r)^2 ≤ ‖p.lift (u (s n))‖^2
  rw [hrep]
  exact p.evaluation_bound _ hx

theorem resolvent_compact : IsCompactOperator p.resolvent := by
  have hc : (0:ℝ) < 1 := by norm_num
  obtain ⟨ι,b,e,he⟩ := greenOperator_eigenbasis hc
  letI := actual_green_index_countable hc b e he
  apply compact_of_square_columns b
  apply summable_of_sum_le (fun i => sq_nonneg _) (c:=1)
  intro s
  have h (i : ι) : Integrable (fun r => (p.resolvent (b i) r)^2) radialMeasure :=
    (Lp.memLp (p.resolvent (b i))).integrable_sq
  have hnorm (i : ι) : ‖p.resolvent (b i)‖^2 = ∫ r, (p.resolvent (b i) r)^2 ∂radialMeasure :=
    real_norm _ _ (Eventually.of_forall fun _ => rfl)
  rw [Finset.sum_congr rfl (fun i _ => hnorm i),←integral_finset_sum _ (fun i _ => h i)]
  have hI : Integrable (fun _r => (1:ℝ)) radialMeasure :=
    continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  apply le_trans (integral_mono_ae (integrable_finset_sum s (fun i _ => h i)) hI
    (finite_column_bound b p.resolvent (fun _ => 1) (fun _ => zero_le_one) p.resolvent_eval s))
  simp [radialMeasure,integral_const]

theorem resolvent_basis :
    ∃ (ι : Type) (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ),
      (∀ i, p.resolvent (b i) = e i • b i) ∧ ∀ i, 0 < e i ∧ e i ≤ 1 := by
  obtain ⟨ι,b,e,he⟩ := compact_symmetric_eigenbasis _ p.resolvent_compact p.resolvent_symmetric
  refine ⟨ι,b,e,he,?_⟩
  intro i
  have h := p.resolvent_positive _ (b.orthonormal.ne_zero i)
  have h' := pow_le_pow_left₀ (norm_nonneg _) (p.proj_bound (b i)) 2
  rw [p.proj_norm_sq] at h'
  simpa only [he,real_inner_smul_right,real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one,
    one_pow,mul_one] using And.intro h h'

end Potential
end UV.SpinGap
