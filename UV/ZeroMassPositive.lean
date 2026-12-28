import UV.ZeroMassGraph

/-! Density and self-adjointness in graph form, and the norm, symmetry and positivity of the complete translated inverse. -/

noncomputable section
open Filter Set
open scoped Topology ComplexConjugate InnerProductSpace
namespace UV.MassShell

set_option maxHeartbeats 900000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {gap t : ℝ} (D : Massive E gap) (ht : 0≤t)

theorem Massive.opNorm : ‖D.R ht‖ ≤ (gap+t)⁻¹ :=
  (D.R ht).opNorm_le_bound _ (inv_nonneg.mpr (add_nonneg D.pos.le ht))
    (fun f => D.norm_bound ht (D.inverse ht f))

theorem Massive.exchange (x y : E) : ⟪D.R ht x,y⟫_ℂ = ⟪x,D.R ht y⟫_ℂ := by
  have h := D.symm (D.inverse ht x) (D.inverse ht y)
  rw [inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,Complex.conj_ofReal] at h
  exact (sub_left_inj.mp h).symm

theorem Massive.positive [CompleteSpace E] : (D.R ht).IsPositive := by
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (D.exchange ht),fun x => ?_⟩
  change 0 ≤ (⟪D.R ht x,x⟫_ℂ).re
  rw [D.exchange]
  exact (mul_nonneg (add_nonneg D.pos.le ht) (sq_nonneg _)).trans (D.cost (D.inverse ht x))

theorem Massive.inj : Function.Injective (D.R ht) := by
  intro x y h
  have hu := D.inverse ht x
  rw [h] at hu
  exact sub_left_inj.mp (D.single hu (D.inverse ht y))

theorem Massive.dense [CompleteSpace E] : DenseRange (D.R ht) := by
  change Dense ((LinearMap.range (D.R ht).toLinearMap : Submodule ℂ E) : Set E)
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  apply Submodule.topologicalClosure_eq_top_iff.mpr
  apply eq_bot_iff.mpr
  intro y hy
  have h : D.R ht y = 0 := by
    apply ext_inner_left ℂ
    intro x
    rw [←D.exchange,inner_zero_right]
    exact (Submodule.mem_orthogonal _ y).mp hy _ ⟨x,rfl⟩
  exact D.inj ht (h.trans (map_zero (D.R ht)).symm)

def Massive.base := D.R (le_refl (0:ℝ))

theorem Massive.at_base (x : E) : D.graph (D.base x) x := by
  simpa only [Complex.ofReal_zero,zero_smul,sub_zero] using D.inverse (le_refl (0:ℝ)) x

theorem Massive.adjoint (x y : E) :
    D.graph x y ↔ ∀ u v,D.graph u v → ⟪v,x⟫_ℂ = ⟪u,y⟫_ℂ := by
  refine ⟨fun h _ _ g => D.symm g h,?_⟩
  intro h
  have he : x = D.base y := by
    apply ext_inner_left ℂ
    intro u
    exact (h _ _ (D.at_base u)).trans (D.symm (D.at_base u) (D.at_base y)).symm
  rw [he]
  exact D.at_base _

theorem Massive.base_unique {x y : E} (h : D.graph x y) : D.base y = x := by
  exact D.unique (le_refl (0:ℝ)) (D.inverse _ y) (by simpa using h)

theorem Massive.equation (x : E) :
    D.R ht x + (t:ℂ) • D.base (D.R ht x) = D.base x := by
  have h := D.base_unique (D.inverse ht x)
  rw [map_sub,map_smul] at h
  exact (eq_sub_iff_add_eq.mp h.symm)

end UV.MassShell