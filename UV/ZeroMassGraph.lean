import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Tactic

/-! A strictly positive mass-squared operator in graph coordinates. We use every positive translate of the graph, including the inverse at zero, on its full Hilbert space. No boundedness is presumed of the mass operator itself. -/

noncomputable section
open Filter Set
open scoped Topology ComplexConjugate InnerProductSpace
namespace UV.MassShell

set_option maxHeartbeats 900000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

structure Massive (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (gap : ℝ) where
  pos : 0<gap
  graph : E → E → Prop
  single : ∀ {x y z},graph x y → graph x z → y=z
  add : ∀ {x y u v},graph x y → graph u v → graph (x+u) (y+v)
  mul : ∀ (a : ℂ) {x y},graph x y → graph (a • x) (a • y)
  symm : ∀ {x y u v},graph x y → graph u v → ⟪y,u⟫_ℂ = ⟪x,v⟫_ℂ
  lower : ∀ {x y},graph x y → gap*‖x‖^2 ≤ (⟪y,x⟫_ℂ).re
  onto : ∀ (t : ℝ),0 ≤ t → ∀ f : E,∃ x,graph x (f - (t:ℂ) • x)

variable {gap t : ℝ} (D : Massive E gap) (ht : 0≤t)

theorem Massive.origin : D.graph 0 0 := by
  obtain ⟨x,h⟩ := D.onto 0 le_rfl 0
  simpa only [zero_smul] using D.mul 0 h

theorem Massive.sub {x y u v : E} (hx : D.graph x y) (hu : D.graph u v) :
    D.graph (x-u) (y-v) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using D.add hx (D.mul (-1) hu)

theorem Massive.cost {x f : E} (h : D.graph x (f - (t:ℂ) • x)) :
    (gap+t)*‖x‖^2 ≤ (⟪f,x⟫_ℂ).re := by
  have h' := D.lower h
  rw [inner_sub_left,inner_smul_left,Complex.conj_ofReal,inner_self_eq_norm_sq_to_K] at h'
  change gap * ‖x‖^2 ≤ (⟪f,x⟫_ℂ - (t:ℂ) * (‖x‖:ℂ)^2).re at h'
  rw [←Complex.ofReal_pow,←Complex.ofReal_mul,Complex.sub_re,Complex.ofReal_re] at h'
  linarith

include ht

theorem Massive.norm_bound {x f : E} (h : D.graph x (f - (t:ℂ) • x)) :
    ‖x‖ ≤ (gap+t)⁻¹ * ‖f‖ := by
  have hg := add_pos_of_pos_of_nonneg D.pos ht
  by_cases hx : x=0
  · rw [hx,norm_zero]
    positivity
  rw [le_inv_mul_iff₀ hg]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hx)
  rw [mul_assoc,←sq]
  exact (D.cost h).trans (re_inner_le_norm (𝕜:=ℂ) f x)

theorem Massive.unique {x y f : E} (hx : D.graph x (f - (t:ℂ) • x))
    (hy : D.graph y (f - (t:ℂ) • y)) : x=y := by
  have h : D.graph (x-y) (0-(t:ℂ) • (x-y)) := by
    rw [smul_sub,show (0:E)-((t:ℂ) • x-(t:ℂ) • y) = (f-(t:ℂ) • x)-(f-(t:ℂ) • y) by abel]
    exact D.sub hx hy
  have hh := D.norm_bound ht h
  rw [norm_zero,mul_zero] at hh
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))

def Massive.solution (f : E) := (D.onto t ht f).choose

theorem Massive.solves (f : E) :
    D.graph (D.solution ht f) (f-(t:ℂ) • D.solution ht f) :=
  (D.onto t ht f).choose_spec

def Massive.linear : E →ₗ[ℂ] E where
  toFun := D.solution ht
  map_add' f g := by
    refine D.unique ht (D.solves ht (f+g)) ?_
    rw [smul_add,add_sub_add_comm]
    exact D.add (D.solves ht f) (D.solves ht g)
  map_smul' a f := by
    refine D.unique ht (D.solves ht (a • f)) ?_
    rw [RingHom.id_apply,smul_comm (t:ℂ) a,←smul_sub]
    exact D.mul a (D.solves ht f)

def Massive.R : E →L[ℂ] E :=
  (D.linear ht).mkContinuous (gap+t)⁻¹ (fun f => D.norm_bound ht (D.solves ht f))

theorem Massive.inverse (f : E) :
    D.graph (D.R ht f) (f-(t:ℂ) • D.R ht f) := D.solves ht f

end UV.MassShell