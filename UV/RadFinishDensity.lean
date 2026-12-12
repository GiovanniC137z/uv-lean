import UV.RadFinishBlocked

/-! In the momentum/normal eigenbasis, completion of the shifted form
domain loses no physical vectors. The compressed physical Hilbert space
is exactly the closed space of allowed rows, including all infinite
superpositions and the entire angular wavefunction. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ComplexInnerProductSpace Topology ENNReal
namespace UV.RadFinish
open ThermalPair

variable {I N X : Type} [MeasurableSpace X] {μ : Measure X}
  {S : Slots I} {R : Normal N μ} {P : Hop S R}

namespace Shift
variable (T : Shift P) (m : ℝ) (B : Block I)

theorem rows_range :
    closure (range ((J S R m T.large).comp (B.rows N).subtypeL)) = (B.rows N : Set (Pair I N)) := by
  classical
  let D := (J S R m T.large).comp (B.rows N).subtypeL
  have hc : IsClosed (B.rows N : Set (Pair I N)) := by
    change IsClosed {x : Pair I N | ∀ d, ¬ B.allowed d → ∀ n, x (d,n) = 0}
    simp only [setOf_forall]
    apply isClosed_iInter
    intro d
    apply isClosed_iInter
    intro _
    apply isClosed_iInter
    intro n
    exact isClosed_eq ((continuous_apply _).comp lp.uniformContinuous_coe.continuous) continuous_const
  refine subset_antisymm (closure_minimal ?_ hc) ?_
  · rintro _ ⟨x,rfl⟩
    exact fun d hd n => T.zero_coord m B x d hd n
  intro x hx
  refine mem_closure_of_tendsto (lp.hasSum_single (by norm_num : (2:ℝ≥0∞) ≠ ⊤) x) ?_
  apply Eventually.of_forall
  intro s
  change (∑ i ∈ s, lp.single 2 i (x i) : Pair I N) ∈ LinearMap.range D.toLinearMap
  apply Submodule.sum_mem
  intro p _
  let z := (weight S R m T.L p)⁻¹ * x p
  have hn : 0 < T.L+free S R m p := by linarith [T.large,free_nn S R m p]
  have hw : weight S R m T.L p ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hu : (lp.single 2 p z : Pair I N) ∈ B.rows N := by
    intro d hd j
    by_cases h : (d,j) = p
    · subst p
      simp [z,hx d hd j]
    exact lp.single_apply_ne _ _ _ h
  refine ⟨⟨_,hu⟩,?_⟩
  change J S R m T.large (lp.single 2 p z) = lp.single 2 p (x p)
  ext q
  rw [J,occupationDiagonal_apply]
  by_cases h : q = p
  · subst q
    simp [lp.single_apply,z,mul_inv_cancel_left₀ hw]
  · rw [lp.single_apply_ne _ _ _ h,lp.single_apply_ne _ _ _ h,mul_zero]

theorem full_range : carrier (J S R m T.large) = ⊤ := by
  apply top_unique
  intro x _
  have h : x ∈ closure (range ((J S R m T.large).comp (Block.empty.rows N).subtypeL)) := by
    rw [T.rows_range]
    exact fun _ hf => (hf (by simp [Block.allowed,Block.empty])).elim
  change x ∈ closure (range (J S R m T.large))
  exact closure_mono (by rintro y ⟨v,rfl⟩; exact ⟨v.val,rfl⟩) h

variable [DecidableEq I]

abbrev Sector := carrier ((T.base m).J.comp (B.rows N).subtypeL)

def physicalMap (x : T.Sector m B) : Pair I N := x.val.val

theorem chart_range : range (T.physicalMap m B) = (B.rows N : Set (Pair I N)) := by
  have hc (x : carrier (J S R m T.large)) :
      x ∈ T.Sector m B ↔ x.val ∈ B.rows N := by
    change x ∈ closure (range ((T.base m).J.comp (B.rows N).subtypeL)) ↔ _
    rw [closure_subtype,← range_comp]
    exact Set.ext_iff.mp (T.rows_range m B) x.val
  ext x
  constructor
  · rintro ⟨u,rfl⟩
    exact (hc _).mp u.property
  · intro hx
    have h : x ∈ carrier (J S R m T.large) := by rw [T.full_range]; trivial
    exact ⟨⟨⟨x,h⟩,(hc _).mpr hx⟩,rfl⟩

end Shift
end UV.RadFinish
