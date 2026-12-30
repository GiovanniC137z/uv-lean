import UV.OperationalLine

/-! Spin and adjoint completeness in the locked endpoint subspace. The frame is normalized only on the physical space. No extension of its range to all source polarizations is needed. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped InnerProductSpace InnerProduct ENNReal Topology ComplexConjugate
namespace UV.SectorPlane
variable {E F K : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] [MeasurableSpace K] {μ : Measure K}



variable {d : Plane E} (L : OrientedLine d) {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {ι : Type*}

def locked (J : F →L[ℂ] H) := J.comp (J†)

theorem locked_selfadjoint (J : F →L[ℂ] H) : (locked J)† = locked J := by
  rw [locked,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint]

theorem locked_resolution (J : F →L[ℂ] H)
    (hJ : (J†).comp J = 1) :
    (locked J)*(locked J) = locked J ∧
    (∀ x : F, locked J (J x) = J x) ∧ (∀ y : H, locked J y = y ↔ ∃ x, J x = y) := by
  have h (x : F) : (J†) (J x) = x := by
    change ((J†).comp J) x = x
    rw [hJ,ContinuousLinearMap.one_apply]
  have e (x : F) : locked J (J x) = J x := congrArg J (h x)
  refine ⟨?_,e,fun y => ⟨fun hy => ⟨(J†) y,hy⟩,?_⟩⟩
  · ext x
    exact e ((J†) x)
  · rintro ⟨x,rfl⟩
    exact e x

theorem locked_matrix_sum (J : F →L[ℂ] H) (b : HilbertBasis ι ℂ F) (x y : H) :
    HasSum (fun i => inner ℂ x (J (b i)) * inner ℂ (J (b i)) y) (inner ℂ x (locked J y)) := by
  have h := b.hasSum_inner_mul_inner ((J†) x) ((J†) y)
  simp only [ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_right] at h
  have e : inner ℂ (J ((J†) x)) y = inner ℂ x (locked J y) :=
    (J.adjoint_inner_right ((J†) x) y).symm.trans (J.adjoint_inner_left ((J†) y) x)
  rw [e] at h
  exact h

theorem locked_positive (J : F →L[ℂ] H) (x : H) :
    inner ℂ x (locked J x) = ↑(‖(J†) x‖^2) := by
  change inner ℂ x (J ((J†) x)) = _
  rw [← ContinuousLinearMap.adjoint_inner_left,inner_self_eq_norm_sq_to_K]
  simp

theorem locked_adjoint_sum (J : F →L[ℂ] H) (b : HilbertBasis ι ℂ F) (x y : H) :
    HasSum (fun i => conj ((InnerProductSpace.toDual ℂ H (J (b i))) x) *
      ((InnerProductSpace.toDual ℂ H (J (b i))) y)) (inner ℂ x (locked J y)) := by
  apply (locked_matrix_sum J b x y).congr_fun
  intro i
  change conj (inner ℂ _ _) * inner ℂ _ _ = _
  rw [inner_conj_symm]

theorem locked_flip (J : F →L[ℂ] H) (x y : H) :
    inner ℂ y (locked J x) = conj (inner ℂ x (locked J y)) := by
  rw [inner_conj_symm,←ContinuousLinearMap.adjoint_inner_right,locked_selfadjoint]

end UV.SectorPlane
