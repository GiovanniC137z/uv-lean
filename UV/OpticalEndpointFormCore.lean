import UV.PauliFierzInverse
import Mathlib.Analysis.InnerProductSpace.Completion

/-! A coercive test form and its Hilbert completion. The comparison criterion below will be derived from the diagonal differential operator and a two-sided perturbation estimate. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

open UniformSpace UniformSpace.Completion ContinuousLinearMap
variable {D X:Type} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  {ι:D→ₗ[ℂ] X} {q:D→D→ℂ}


structure Trial (ι:D→ₗ[ℂ] X) (q:D→D→ℂ) : Prop where
  faithful: Function.Injective ι
  total: DenseRange ι
  swap:∀ x y,conj (q y x)=q x y
  add:∀ x y z,q (x+y) z=q x z+q y z
  scale:∀ x y c,q (c • x) y=conj c*q x y
  lower:∀ x,‖ι x‖^2≤(q x x).re
  control:∃ C:ℝ,∀ y,∃ d:ℝ,∀ x,(q x x).re≤C*(q (x-y) (x-y)).re+d*‖ι x‖

structure Closed (ι:D→ₗ[ℂ] X) (q:D→D→ℂ) where
  Y:Type
  [g:NormedAddCommGroup Y]
  [ip:InnerProductSpace ℂ Y]
  [complete:CompleteSpace Y]
  z:D→ₗ[ℂ] Y
  j:Y→L[ℂ] X
  dense:DenseRange z
  test:∀ x,j (z x)=ι x
  law:∀ x y,⟪z x,z y⟫=q x y
attribute [instance] Closed.g Closed.ip Closed.complete

def Trial.inner (a:Trial ι q) : InnerProductSpace.Core ℂ D where
  inner:=q
  conj_inner_symm:=a.swap
  add_left:=a.add
  smul_left:=a.scale
  re_inner_nonneg x:=(sq_nonneg _).trans (a.lower x)
  definite x h:=by
    have s:=a.lower x
    rw [h,Complex.zero_re] at s
    apply a.faithful
    rw [map_zero,←norm_eq_zero]
    exact (sq_eq_zero_iff.mp (le_antisymm s (sq_nonneg _)))

def Trial.close (a:Trial ι q) : Closed ι q:=by
  letI : InnerProductSpace.Core ℂ D:=a.inner
  letI : NormedAddCommGroup D:=InnerProductSpace.Core.toNormedAddCommGroup (𝕜:=ℂ)
  letI : InnerProductSpace ℂ D:=InnerProductSpace.ofCore a.inner
  have b:∀ x,‖ι x‖≤1*‖x‖:=by
    intro x
    rw [one_mul,←sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),norm_sq_eq_re_inner (𝕜:=ℂ) x]
    exact a.lower x
  let t:=ι.mkContinuous 1 b
  let i:D→L[ℂ] Completion D:=toComplL
  have di:DenseRange i:=denseRange_coe
  have ui:IsUniformInducing i:=isUniformInducing_coe D
  exact ⟨Completion D,i.toLinearMap,t.extend i di ui,di,t.extend_eq i di ui,fun x y=>inner_coe x y⟩

end UV.WilsonForm
