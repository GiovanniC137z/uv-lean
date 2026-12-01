import UV.VisitCycleNuclearPivot

/-! The reciprocal two-slot cycle of weights one and zero. The charged
slots can be different Hilbert spaces; the bounded return need not be compact. -/
noncomputable section
namespace UV.VisitCycle
open Filter UV.ThermalPair.Duhamel UV.SectorPlane
open scoped ComplexInnerProductSpace Topology

variable {H G I J K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

private theorem return_expansions (u : I → H) (v : I → G) {T : H →L[ℂ] G}
    (cost : Summable (fun i => ‖u i‖*‖v i‖))
    (series : HasSum (fun i => (innerSL ℂ (u i)).smulRight (v i)) T) (S : G →L[ℂ] H) :
    (Summable (fun i => ‖S.adjoint (u i)‖*‖v i‖) ∧
      HasSum (fun i => (innerSL ℂ (S.adjoint (u i))).smulRight (v i)) (T.comp S)) ∧
    (Summable (fun i => ‖u i‖*‖S (v i)‖) ∧
      HasSum (fun i => (innerSL ℂ (u i)).smulRight (S (v i))) (S.comp T)) := by
  have major := cost.mul_left ‖S‖
  refine ⟨⟨major.of_nonneg_of_le (fun _ => by positivity) (fun i => ?_),?_⟩,
    ⟨major.of_nonneg_of_le (fun _ => by positivity) (fun i => ?_),?_⟩⟩
  · have bound := S.adjoint.le_opNorm (u i)
    rw [ContinuousLinearMap.adjoint.norm_map] at bound
    exact (mul_le_mul_of_nonneg_right bound (norm_nonneg _)).trans_eq (mul_assoc ..)
  · convert series.mapL ((ContinuousLinearMap.compL ℂ G H G).flip S) using 1
    funext i
    ext x
    simp [ContinuousLinearMap.adjoint_inner_left]
  · exact (mul_le_mul_of_nonneg_left (S.le_opNorm (v i)) (norm_nonneg _)).trans_eq (mul_left_comm ..)
  · convert series.mapL (ContinuousLinearMap.compL ℂ H G H S) using 1
    funext i
    ext x
    simp

/-- Cyclicity for a nuclear arrow and an arbitrary bounded return, with
the two traces taken in independent complete Hilbert bases. -/
theorem rectangular_cycle_trace (b : HilbertBasis J ℂ G) (d : HilbertBasis K ℂ H)
    (u : I → H) (v : I → G) {T : H →L[ℂ] G} (S : G →L[ℂ] H)
    (cost : Summable (fun i => ‖u i‖*‖v i‖))
    (series : HasSum (fun i => (innerSL ℂ (u i)).smulRight (v i)) T) :
    diagonalTrace b (T.comp S) = diagonalTrace d (S.comp T) := by
  obtain ⟨⟨ha,sa⟩,⟨hb,sb⟩⟩ := return_expansions u v cost series S
  rw [diagonalTrace_of_rank_series b _ _ ha sa, diagonalTrace_of_rank_series d _ _ hb sb]
  simp only [ContinuousLinearMap.adjoint_inner_left]

/-- Eliminating either end of a reciprocal pair gives the same nonzero
ordinary determinant. The finite sections here compress each composed return. -/
theorem rectangular_pivot_exchange [DecidableEq J] [DecidableEq K]
    (b : HilbertBasis J ℂ G) (d : HilbertBasis K ℂ H)
    (u : I → H) (v : I → G) {T : H →L[ℂ] G} (S : G →L[ℂ] H)
    (cost : Summable (fun i => ‖u i‖*‖v i‖))
    (series : HasSum (fun i => (innerSL ℂ (u i)).smulRight (v i)) T)
    (chart : ‖T‖*‖S‖ < 1) :
    let A := T.comp S
    let B := S.comp T
    pivotDet b A = pivotDet d B ∧ pivotDet b A ≠ 0 ∧
    Tendsto (fun s : Finset J => (1-schurSection b s A).det) atTop (𝓝 (pivotDet b A)) ∧
    Tendsto (fun t : Finset K => (1-schurSection d t B).det) atTop (𝓝 (pivotDet b A)) := by
  intro A B
  have cross (n : ℕ) : (A^n).comp T = T.comp (B^n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ' A,pow_succ' B]
      change A.comp ((A^n).comp T) = A.comp (T.comp (B^n))
      rw [ih]
  have cyclic (n : ℕ) : diagonalTrace b (A^(n+1)) = diagonalTrace d (B^(n+1)) := by
    rw [pow_succ A,pow_succ B]
    change diagonalTrace b (((A^n).comp T).comp S) = diagonalTrace d (((B^n).comp S).comp T)
    rw [cross]
    exact rectangular_cycle_trace b d u v ((B^n).comp S) cost series
  have same : pivotDet b A = pivotDet d B := by
    unfold pivotDet
    rw [rectangular_cycle_trace b d u v S cost series]
    simp_rw [show ∀ n : ℕ, diagonalTrace b (A^(n+2)) = diagonalTrace d (B^(n+2)) from fun n => cyclic (n+1)]
    rfl
  obtain ⟨⟨ha,sa⟩,⟨hb,sb⟩⟩ := return_expansions u v cost series S
  have na : NuclearCost I A _ := ⟨_,_,ha,le_rfl,sa⟩
  have nb : NuclearCost I B _ := ⟨_,_,hb,le_rfl,sb⟩
  have la := nuclear_pivot_sections b na ((T.opNorm_comp_le S).trans_lt chart)
  have small : ‖S‖*‖T‖<1 := mul_comm ‖T‖ ‖S‖ ▸ chart
  have lb := nuclear_pivot_sections d nb ((S.opNorm_comp_le T).trans_lt small)
  exact ⟨same,la.1,la.2,same.symm ▸ lb.2⟩

end UV.VisitCycle
