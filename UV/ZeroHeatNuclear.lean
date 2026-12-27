import UV.ZeroHeatSpin

/-! A concrete trace class decomposition of minus the normalized
heat-link hopping. The incoming and outgoing vectors live on the same
physical torus as the massive inverse. -/

noncomputable section
open MeasureTheory UV.SectorPlane UV.RelativeSoft UV.HeatLinkMarks UV.FurtherCurvatureShell
open UV.ExpandedFredholm
open scoped ComplexInnerProductSpace ContDiff
namespace UV.CellSpectrum

theorem nuclear_columns {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (b : HilbertBasis I ℂ H) (T : H →L[ℂ] H)
    (hs : Summable (fun i => ‖T (b i)‖)) :
    Summable (fun i => ‖b i‖ * ‖T (b i)‖) ∧ nuclearOperator b (fun i => T (b i)) = T := by
  have hn : Summable (fun i => ‖b i‖ * ‖T (b i)‖) := by
    simpa only [b.orthonormal.norm_eq_one,one_mul] using hs
  refine ⟨hn,?_⟩
  apply ContinuousLinearMap.ext
  intro x
  have ho := (ContinuousLinearMap.apply ℂ H x).hasSum
    (nuclear_operator_summable b (fun i => T (b i)) hn).hasSum
  apply ho.unique
  simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, nuclear_rank_one_apply,
    map_smul,HilbertBasis.repr_apply_apply] using T.hasSum (b.hasSum_repr x)

variable (D : ChordFrame) {σ : ℝ} (hs : 0 < σ) (e m : ℝ) {A : OSFourSpace → OSFourSpace}

def minusHop (ha : Continuous A) : Fiber D 4 →L[ℂ] Fiber D 4 :=
  -((m : ℂ)⁻¹ • fullHop D.basis hs e ha)

theorem minus_apply (ha : Continuous A) (f : Fiber D 4) :
    minusHop D hs e m ha f = -((m:ℂ)⁻¹ • fullHop D.basis hs e ha f) := rfl

theorem nuclear_hop (ha : ContDiff ℝ ∞ A) (hp : LatticePeriodic D.basis A) :
    let b := spinBasis D 4
    let T := minusHop D hs e m ha.continuous
    Summable (fun i => ‖b i‖ * ‖T (b i)‖) ∧ nuclearOperator b (fun i => T (b i)) = T := by
  apply nuclear_columns
  simpa only [minus_apply,norm_neg,norm_smul] using (full_column_sum D hs e ha hp).mul_left ‖(m:ℂ)⁻¹‖

abbrev HalfIndex := Fin 2 × TorusMode
abbrev WholeIndex := Fin 4 × TorusMode

def splitSlots : Fin 2 ⊕ Fin 2 → Fin 4 := Sum.elim (spinSlot true) (spinSlot false)

theorem split_bijective : Function.Bijective splitSlots := by
  unfold Function.Bijective Function.Injective Function.Surjective
  decide

def blockOrder : HalfIndex ⊕ HalfIndex ≃ WholeIndex :=
  (Equiv.sumProdDistrib (Fin 2) (Fin 2) TorusMode).symm.trans
    ((Equiv.ofBijective splitSlots split_bijective).prodCongr (Equiv.refl TorusMode))

theorem order_orthonormal : Orthonormal ℂ (spinVector D 4 ∘ blockOrder) :=
  (spin_orthonormal D 4).comp _ blockOrder.injective

theorem order_complete : (Submodule.span ℂ (Set.range (spinVector D 4 ∘ blockOrder)))ᗮ = ⊥ := by
  rw [Set.range_comp, blockOrder.surjective.range_eq, Set.image_univ, spin_complete]

def blockBasis : HilbertBasis (HalfIndex ⊕ HalfIndex) ℂ (Fiber D 4) :=
  HilbertBasis.mkOfOrthogonalEqBot (order_orthonormal D) (order_complete D)

theorem block_vector (k : HalfIndex ⊕ HalfIndex) :
    blockBasis D k = spinVector D 4 (blockOrder k) :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot (order_orthonormal D) (order_complete D)) k

end UV.CellSpectrum