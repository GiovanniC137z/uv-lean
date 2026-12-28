import UV.ZeroMassFamily
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! Positive square roots on their natural domains. The graph relation for the root is the inverse graph of its bounded reciprocal. Squaring recovers the original translated graph exactly. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ComplexConjugate InnerProductSpace
namespace UV.MassShell

set_option maxHeartbeats 900000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open Real
variable {gap q : ℝ} (D : Massive E gap) (hq : 0≤q)

def Massive.radical (q : ℝ) := cfc (fun s => √(ratio (max q 0) s)) D.base

theorem Massive.radical_positive (q : ℝ) :
    (D.radical q).IsPositive := by
  apply (ContinuousLinearMap.nonneg_iff_isPositive _).mp
  exact cfc_nonneg (fun _ _ => sqrt_nonneg _)

theorem Massive.radical_square (q : ℝ) :
    D.radical q * D.radical q = D.res q := by
  have hc := (D.ratio_cont (le_max_right q 0)).sqrt
  unfold radical res
  rw [←cfc_mul _ _ _ hc hc,D.ratio_operator]
  apply cfc_congr
  intro s hs
  have hn := (D.bounds hs).1
  have hp := le_max_right q (0:ℝ)
  exact mul_self_sqrt (by unfold ratio; positivity)

theorem Massive.radical_inj (q : ℝ) : Function.Injective (D.radical q) := by
  intro u v h
  apply D.inj (le_max_right q 0)
  change D.res q u = D.res q v
  rw [←D.radical_square]
  change D.radical q (D.radical q u) = D.radical q (D.radical q v)
  rw [h]

def Massive.root (q : ℝ) (x y : E) := D.radical q y = x

theorem Massive.root_adjoint (q : ℝ) (x y : E) :
    D.root q x y ↔ ∀ u v,D.root q u v → ⟪v,x⟫_ℂ = ⟪u,y⟫_ℂ := by
  have he (u v : E) : ⟪D.radical q u,v⟫_ℂ = ⟪u,D.radical q v⟫_ℂ :=
    (D.radical_positive q).isSelfAdjoint.isSymmetric u v
  refine ⟨?_,?_⟩
  · intro hx u v hu
    rw [←show D.radical q y = x from hx,←show D.radical q v = u from hu]
    exact (he v y).symm
  · intro h
    apply ext_inner_left ℂ
    intro z
    exact (he z y).symm.trans (h _ z rfl).symm

theorem Massive.root_positive (q : ℝ) {x y : E} (h : D.root q x y) :
    0 ≤ (⟪y,x⟫_ℂ).re := by
  rw [←show D.radical q y = x from h]
  exact (D.radical_positive q).re_inner_nonneg_right _

include hq

theorem Massive.root_square (x z : E) :
    (∃ y,D.root q x y ∧ D.root q y z) ↔ D.graph x (z-(q:ℂ) • x) := by
  have he : D.radical q (D.radical q z) = D.R hq z :=
    DFunLike.congr_fun ((D.radical_square q).trans (D.res_eq hq)) z
  constructor
  · rintro ⟨y,hx,hy⟩
    unfold root at hx hy
    rw [hy,hx] at he
    rw [he]
    exact D.inverse _ _
  · intro h
    exact ⟨_,he.trans (D.unique hq (D.inverse hq z) h),rfl⟩

end UV.MassShell