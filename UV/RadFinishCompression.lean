import UV.RadFinishResolvent

/-! Compression to a closed configuration subspace and spectral states of
its actual form. The reference vacuum need not belong to the subspace. -/
noncomputable section
open Set Filter ContinuousLinearMap
open scoped ComplexInnerProductSpace Topology
namespace UV.RadFinish

variable {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The ambient Hilbert space for a restricted form is the closure of
the embedded vectors in the physical Hilbert norm. -/
def carrier (J : V →L[ℂ] H) : Submodule ℂ H := (LinearMap.range J.toLinearMap).topologicalClosure

instance carrier_complete (J : V →L[ℂ] H) : CompleteSpace (carrier J) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

def embed (J : V →L[ℂ] H) : V →L[ℂ] carrier J :=
  J.codRestrict _ fun x => Submodule.le_topologicalClosure _ ⟨x,rfl⟩

omit [CompleteSpace V] [CompleteSpace H] in
theorem embed_dense (J : V →L[ℂ] H) : DenseRange (embed J) := by
  intro x
  apply closure_subtype.mpr
  have hr : (Subtype.val '' range (embed J)) = range J := by
    rw [← range_comp]
    rfl
  rw [hr]
  exact x.property

def liftForm (J : V →L[ℂ] H) (hc : IsCompactOperator J) (hi : Function.Injective J)
    (A : V →L[ℂ] V) (ha : ‖A‖ < 1) (hs : ∀ x y, ⟪A x,y⟫=⟪x,A y⟫) :
    Form V (carrier J) where
  J := embed J
  dense := embed_dense J
  injective := fun _ _ h => hi (congrArg Subtype.val h)
  compact := hc.codRestrict (V := carrier J) (fun x => Submodule.le_topologicalClosure _ ⟨x,rfl⟩)
    (Submodule.isClosed_topologicalClosure _)
  A := A
  small := ha
  symm := hs

namespace Form
variable (F : Form V H) (W : Submodule ℂ V) [CompleteSpace W]

def compress : Form W (carrier (F.J.comp W.subtypeL)) :=
  liftForm (F.J.comp W.subtypeL) (F.compact.comp_clm _)
    (fun _ _ h => Subtype.ext (F.injective h))
    (W.subtypeL.adjoint.comp (F.A.comp W.subtypeL)) (by
      apply lt_of_le_of_lt _ F.small
      apply (opNorm_comp_le ..).trans
      rw [adjoint.norm_map]
      have h := W.norm_subtypeL_le
      exact (mul_le_of_le_one_left (norm_nonneg _) h).trans
        ((opNorm_comp_le ..).trans (mul_le_of_le_one_right (norm_nonneg _) h)))
    (by
      intro x y
      simp only [comp_apply, adjoint_inner_left, adjoint_inner_right, F.symm])

omit [CompleteSpace H] in
theorem compressed_norm (x : W) : ‖(F.compress W).J x‖ = ‖F.J x‖ := rfl

omit [CompleteSpace H] in
theorem compressed_pair (x y : W) :
    ⟪x,(F.compress W).B y⟫ = ⟪(x : V),F.B y⟫ := by
  change ⟪x,y + W.subtypeL.adjoint (F.A y)⟫ = ⟪(x : V),(y : V) + F.A y⟫
  rw [inner_add_right,inner_add_right,adjoint_inner_right]
  rfl

omit [CompleteSpace H] in
theorem compressed_energy (x : W) : (F.compress W).energy x = F.energy x :=
  congrArg Complex.re (F.compressed_pair W x x)

structure Levels (F : Form V H) where
  ι : Type
  basis : HilbertBasis ι ℂ H
  invEnergy : ι → ℝ
  eigen : ∀ i, 0 < invEnergy i ∧ F.R (basis i) = (invEnergy i : ℂ) • basis i

def levels : F.Levels :=
  Classical.choice (show Nonempty F.Levels from by
    obtain ⟨ι,_,b,e,h⟩ := F.diagonal
    exact ⟨⟨ι,b,e,h⟩⟩)

theorem energy_of_level (i : F.levels.ι) :
    ∃ u, F.J u = F.levels.basis i ∧ ‖F.J u‖ = 1 ∧
      F.energy u = (F.levels.invEnergy i)⁻¹ := by
  obtain ⟨u,hu,he⟩ := F.eigen_energy (F.levels.eigen i).1 (F.levels.eigen i).2
  refine ⟨u,hu,by rw [hu,F.levels.basis.orthonormal.norm_eq_one],?_⟩
  simpa only [F.levels.basis.orthonormal.norm_eq_one,one_pow,mul_one] using he

theorem curve_lower (E : ℝ) (h : ∀ v, E*‖F.J v‖^2 ≤ F.energy v)
    (i : (F.compress W).levels.ι) :
    E ≤ ((F.compress W).levels.invEnergy i)⁻¹ := by
  obtain ⟨u,_,h₁,h₂⟩ := (F.compress W).energy_of_level i
  rw [F.compressed_norm W] at h₁
  rw [F.compressed_energy W] at h₂
  simpa only [h₁,h₂,one_pow,mul_one] using h u

end Form
end UV.RadFinish
