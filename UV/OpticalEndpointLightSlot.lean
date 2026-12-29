import UV.OpticalEndpointLightClosed

/-! Finite oscillator tests include every vector of the remaining form domain. They separate all levels in the ambient Hilbert space. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

namespace Mode
variable {V Z H:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (M:Mode V Z)

def slot (n:ℕ) (a:V):M.D:=⟨lp.single 2 n a,by
  change Summable (fun i:ℕ=>(i:ℝ)*‖M.J (lp.single 2 (E:=fun _:ℕ=>V) n a i)‖^2)
  refine summable_of_ne_finset_zero (s:={n}) (fun i h=>?_ )
  rw [lp.single_apply_ne _ _ _ (mt Finset.mem_singleton.mpr h),map_zero,norm_zero]
  ring⟩
theorem slot_at (n:ℕ) (a:V) (i:ℕ):(M.slot n a).val i=if i=n then a else 0:=by
  by_cases h:i=n
  · subst i
    exact (lp.single_apply_self ..).trans (if_pos rfl).symm
  exact (lp.single_apply_ne _ _ _ h).trans (if_neg h).symm

theorem slot_base (n:ℕ) (a:V):M.base (M.slot n a)=lp.single 2 n (M.J a):=by
  refine lp.ext <| funext fun i=>?_
  rw [M.base_at,M.slot_at]
  by_cases h:i=n
  · rw [if_pos h,h,lp.single_apply_self]
  rw [if_neg h,map_zero,lp.single_apply_ne _ _ _ h]

theorem total_base [CompleteSpace Z]:DenseRange M.base:=by
  have h:(LinearMap.range M.base)ᗮ=⊥:=by
    rw [eq_bot_iff]
    intro u hu
    change u=0
    refine lp.ext <| funext fun i=>?_
    have o:∀ z:Z,⟪z,u i⟫=0:=by
      intro z
      refine M.total.induction_on (p:=fun y=>⟪y,u i⟫=0) z
        (isClosed_eq (by fun_prop) continuous_const) fun v=>?_
      have e:⟪M.base (M.slot i v),u⟫=0:=(Submodule.mem_orthogonal _ u).mp hu _ ⟨_,rfl⟩
      rwa [slot_base,lp.inner_single_left] at e
    exact inner_self_eq_zero.mp (o (u i))
  have u:((LinearMap.range M.base).topologicalClosure)=⊤:=by
    apply Submodule.orthogonal_eq_bot_iff.mp
    rw [eq_bot_iff,←h]
    exact Submodule.orthogonal_le (Submodule.le_topologicalClosure _)
  exact fun x=>show x∈(LinearMap.range M.base).topologicalClosure from by rw [u];trivial

end Mode

end UV.RadialLight
