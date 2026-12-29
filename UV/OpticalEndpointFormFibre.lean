import UV.OpticalEndpointFormIntegration
import UV.OpticalEndpointFormSupports

/-! Measurable fibrewise forms with bounded matrix elements on compact radial sets. The diagonal also has locally bounded columns into the fibre Hilbert space. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

open scoped ComplexInnerProductSpace
variable {V S:Type} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {π₀:V→ₗ[ℂ] S}


abbrev Form (V:Type):=ℝ→V→V→ℂ

structure Fibre (n:Form V) : Prop where
  pair:∀ r,Pairing (n r)
  measurable:∀ x y,Measurable (fun r=>n r x y)
  local_bound:∀ (x y:V) (K:Set ℝ),IsCompact K→K⊆interval→
    ∃ A:ℝ,∀ r∈K,‖n r x y‖≤A

def Columns (π₀:V→ₗ[ℂ] S) (n:Form V):Prop:=∀ (y:V) (K:Set ℝ),IsCompact K→K⊆interval→
    ∃ A:ℝ,0≤A ∧ ∀ x:V,∀ r∈K,‖n r x y‖≤A*‖π₀ x‖

variable {n:Form V}
theorem column_local (h:Columns π₀ n) (x y:V) (K:Set ℝ) (a:IsCompact K) (b:K⊆interval):
    ∃ A:ℝ,∀ r∈K,‖n r x y‖≤A:=by
  obtain ⟨c,_,u⟩:=h y K a b
  exact ⟨_,u x⟩

theorem Pairing.right_add {q:V→V→ℂ} (a:Pairing q) (x y z:V):
    q x (y+z)=q x y+q x z:=by
  rw [←a.swap x (y+z),a.add,map_add,a.swap,a.swap]

theorem Pairing.right_smul {q:V→V→ℂ} (a:Pairing q) (x y:V) (c:ℂ):
    q x (c • y)=c*q x y:=by
  rw [←a.swap x (c • y),a.scale,map_mul,starRingEnd_self_apply,a.swap]

namespace Fibre
variable (h:Fibre n)
include h

theorem test_m (x y:C V):Measurable (fun r=>n r (x.val r) (y.val r)):=by
  rcases x with ⟨x,hx⟩
  dsimp only
  induction hx using Submodule.span_induction with
  | zero=>simp only [Pi.zero_apply,fun r=>(positive_tests (h.pair r) _).1];exact measurable_const
  | add _ _ _ _ a b=>simp only [Pi.add_apply,(h.pair _).add];exact a.add b
  | smul _ _ _ a=>simp only [Pi.smul_apply,(h.pair _).scale];exact measurable_const.mul a
  | mem x p=>
    obtain ⟨f,v,hf,rfl⟩:=p
    simp only [(h.pair _).scale]
    apply Measurable.mul (continuous_star.measurable.comp hf.1.continuous.measurable)
    rcases y with ⟨y,hy⟩
    dsimp only
    induction hy using Submodule.span_induction with
    | zero=>simp only [Pi.zero_apply,fun r=>(positive_tests (h.pair r) v).2];exact measurable_const
    | add _ _ _ _ a b=>simp only [Pi.add_apply,(h.pair _).right_add];exact a.add b
    | smul _ _ _ a=>simp only [Pi.smul_apply,(h.pair _).right_smul];exact measurable_const.mul a
    | mem y t=>
      obtain ⟨g,w,hg,rfl⟩:=t
      simp only [(h.pair _).right_smul]
      exact hg.1.continuous.measurable.mul (h.measurable v w)
end Fibre

end UV.WilsonForm
