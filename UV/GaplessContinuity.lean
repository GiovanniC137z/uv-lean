import UV.GaplessTransfer
import Mathlib.Analysis.Matrix.Order

/-! Continuity of the positive root along any continuous squared path in finite dimension. Use bounded compact sets and uniqueness, without tracking moving eigenvectors. -/

noncomputable section
open Real Set Filter MeasureTheory
open Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder ComplexConjugate
namespace UV.VariationFinish
variable {ι : Type*} [Fintype ι] [DecidableEq ι]



open scoped MatrixOrder

omit [DecidableEq ι] in
theorem positive_cone_closed :
    IsClosed {X : MatrixC ι | X.PosSemidef} := by
  have h1 : IsClosed {X : MatrixC ι | X.IsHermitian} :=
    isClosed_eq continuous_id.matrix_conjTranspose continuous_id
  have h2 (v : ι → ℂ) : IsClosed {X : MatrixC ι | 0 ≤ star v ⬝ᵥ (X *ᵥ v)} :=
    isClosed_le continuous_const (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const))
  change IsClosed {X : MatrixC ι | X.IsHermitian ∧ ∀ v, 0 ≤ star v ⬝ᵥ (X *ᵥ v)}
  simp only [setOf_and,setOf_forall]
  exact h1.inter (isClosed_iInter h2)

theorem square_continuity {A : ℝ → MatrixC ι} {t : ℝ}
    (h : ContinuousAt (fun u => A u*A u) t)
    (hc : ∀ᶠ z in 𝓝 t, SpectralLower (A z) 0) : ContinuousAt A t := by
  have ht := hc.self_of_nhds.positive
  let R := ‖A t*A t‖+1
  have hb : ∀ᶠ z in 𝓝 t, A z ∈ Metric.closedBall (0 : MatrixC ι) R := by
    filter_upwards [hc,h.norm (gt_mem_nhds (show ‖A t*A t‖<R by simp [R]))] with z hz he
    have hsq : ‖A z*A z‖=‖A z‖*‖A z‖ := by
      have e : star (A z)=A z := hz.positive.1
      simpa only [e] using CStarRing.norm_star_mul_self (x:=A z)
    change ‖A z*A z‖<R at he
    rw [Metric.mem_closedBall,dist_zero_right]
    have hR : 1 ≤ R := by unfold R; linarith [norm_nonneg (A t*A t)]
    nlinarith [norm_nonneg (A z)]
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε hε
  let S := Metric.closedBall (0:MatrixC ι) R ∩ {X : MatrixC ι | X.PosSemidef} ∩
    {X | ε ≤ dist X (A t)}
  have hS : IsCompact S := ((isCompact_closedBall _ _).inter_right positive_cone_closed).inter_right
    (isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hn : A t*A t ∉ (fun X => X*X) '' S := by
    rintro ⟨X,⟨⟨_,hp⟩,he⟩,heq⟩
    have eq := (CFC.sq_eq_sq_iff X (A t) (Matrix.PosSemidef.nonneg hp) ht.nonneg).mp (by simpa only [pow_two] using heq)
    exact hε.not_ge (by simpa only [mem_setOf_eq,eq,dist_self] using he)
  filter_upwards [hc,hb,h ((hS.image (continuous_id.mul continuous_id)).isClosed.isOpen_compl.mem_nhds hn)]
    with z hz hzr hne
  exact lt_of_not_ge fun hge => hne ⟨_,⟨⟨hzr,hz.positive⟩,hge⟩,rfl⟩

end UV.VariationFinish
