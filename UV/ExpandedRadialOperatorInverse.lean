import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-!
The inverse of a bounded, injective, symmetric Hilbert-space operator,
with its actual range as domain.  These lemmas use mathlib's unbounded
operator and adjoint definitions; no self-adjointness or domain identity
is included as an extra hypothesis.
-/

noncomputable section

open Set
open scoped InnerProductSpace

namespace UV.ExpandedRadialOperator

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The actual range, before taking any topological closure. -/
def inverseDomain (G : E →L[𝕜] E) : Submodule 𝕜 E :=
  LinearMap.range G.toLinearMap

/-- The unique inverse on the actual range of an injective bounded map. -/
def inverseOperator (G : E →L[𝕜] E) (hG : Function.Injective G) : E →ₗ.[𝕜] E where
  domain := inverseDomain G
  toFun := (LinearEquiv.ofInjective G.toLinearMap hG).symm.toLinearMap

/-- The input `G f` regarded as a vector in the inverse domain. -/
def rangeVector (G : E →L[𝕜] E) (f : E) : inverseDomain G :=
  ⟨G f, ⟨f, rfl⟩⟩

theorem green_inverse (G : E →L[𝕜] E) (hG : Function.Injective G)
    (u : (inverseOperator G hG).domain) :
    G (inverseOperator G hG u) = u := by
  exact LinearEquiv.ofInjective_symm_apply G.toLinearMap u

theorem inverse_green (G : E →L[𝕜] E) (hG : Function.Injective G) (f : E) :
    inverseOperator G hG (rangeVector G f) = f := by
  apply hG
  exact green_inverse G hG (rangeVector G f)

theorem mem_inverse_graph_iff (G : E →L[𝕜] E) (hG : Function.Injective G)
    (p : E × E) :
    p ∈ (inverseOperator G hG).graph ↔ G p.2 = p.1 := by
  rw [LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨u, hu, h⟩
    rw [← h, green_inverse, hu]
  · intro h
    refine ⟨⟨p.1, ⟨p.2, h⟩⟩, rfl, ?_⟩
    apply hG
    rw [green_inverse]
    exact h.symm

theorem inverse_domain_dense [CompleteSpace E] (G : E →L[𝕜] E) (hG : Function.Injective G)
    (hS : G.toLinearMap.IsSymmetric) :
    Dense ((inverseOperator G hG).domain : Set E) := by
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  have hker : LinearMap.ker G = ⊥ := LinearMap.ker_eq_bot.mpr hG
  have h := G.orthogonal_ker
  rw [hS.clm_adjoint_eq] at h
  change (LinearMap.range G).topologicalClosure = ⊤
  rw [← h, hker, Submodule.bot_orthogonal_eq_top]

theorem inverse_formal_selfAdjoint (G : E →L[𝕜] E) (hG : Function.Injective G)
    (hS : G.toLinearMap.IsSymmetric) :
    (inverseOperator G hG).IsFormalAdjoint (inverseOperator G hG) := by
  intro u v
  have h := hS (inverseOperator G hG u) (inverseOperator G hG v)
  change ⟪G (inverseOperator G hG u), inverseOperator G hG v⟫_𝕜 =
    ⟪inverseOperator G hG u, G (inverseOperator G hG v)⟫_𝕜 at h
  rw [green_inverse, green_inverse] at h
  exact h.symm

/-- The adjoint has exactly the same graph, so there is no larger hidden
adjoint domain. -/
theorem inverse_adjoint_eq [CompleteSpace E] (G : E →L[𝕜] E) (hG : Function.Injective G)
    (hS : G.toLinearMap.IsSymmetric) :
    (inverseOperator G hG).adjoint = inverseOperator G hG := by
  apply LinearPMap.eq_of_eq_graph
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint (inverse_domain_dense G hG hS)]
  ext p
  rw [Submodule.mem_adjoint_iff, mem_inverse_graph_iff]
  constructor
  · intro h
    apply ext_inner_left 𝕜
    intro f
    have he := h (G f) f ((mem_inverse_graph_iff G hG (G f, f)).mpr rfl)
    have hs := hS f p.2
    exact hs.symm.trans (sub_eq_zero.mp he).symm
  · intro h a b hab
    have hg := (mem_inverse_graph_iff G hG (a, b)).mp hab
    change G b = a at hg
    have hs := hS b p.2
    change ⟪G b, p.2⟫_𝕜 = ⟪b, G p.2⟫_𝕜 at hs
    rw [← h, ← hg, hs, sub_self]

theorem inverse_selfAdjoint [CompleteSpace E] (G : E →L[𝕜] E) (hG : Function.Injective G)
    (hS : G.toLinearMap.IsSymmetric) :
    IsSelfAdjoint (inverseOperator G hG) :=
  (LinearPMap.isSelfAdjoint_def).mpr (inverse_adjoint_eq G hG hS)

theorem inverse_closed [CompleteSpace E] (G : E →L[𝕜] E) (hG : Function.Injective G)
    (hS : G.toLinearMap.IsSymmetric) :
    (inverseOperator G hG).IsClosed :=
  (inverse_selfAdjoint G hG hS).isClosed

theorem inverse_surjective (G : E →L[𝕜] E) (hG : Function.Injective G) :
    Function.Surjective (inverseOperator G hG) := by
  intro f
  exact ⟨rangeVector G f, inverse_green G hG f⟩

theorem eigenvalue_ne_zero (G : E →L[𝕜] E) (hG : Function.Injective G)
    {e : 𝕜} {v : E} (hv : v ≠ 0) (he : G v = e • v) : e ≠ 0 := by
  intro h
  apply hv
  apply hG
  simpa [h] using he

theorem eigenvector_mem_domain (G : E →L[𝕜] E) (hG : Function.Injective G)
    {e : 𝕜} {v : E} (he : e ≠ 0) (hv : G v = e • v) :
    v ∈ (inverseOperator G hG).domain := by
  refine ⟨e⁻¹ • v, ?_⟩
  simp [map_smul, hv, smul_smul, he]

theorem inverse_eigenvector (G : E →L[𝕜] E) (hG : Function.Injective G)
    {e : 𝕜} {v : E} (he : e ≠ 0) (hv : G v = e • v)
    (hmem : v ∈ (inverseOperator G hG).domain) :
    inverseOperator G hG ⟨v, hmem⟩ = e⁻¹ • v := by
  apply hG
  rw [green_inverse, map_smul, hv, smul_smul, inv_mul_cancel₀ he, one_smul]

end UV.ExpandedRadialOperator
