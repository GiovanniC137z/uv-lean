import UV.ZeroMassPositive

/-! Extend a spectral operation from the dense range of the bounded inverse. The construction uses uniform continuity on the actual range and also applies to bounded multipliers without a limit at infinite mass. -/

noncomputable section
open Filter Set
open scoped Topology ComplexConjugate InnerProductSpace
namespace UV.MassShell

set_option maxHeartbeats 900000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable {B A : E →L[ℂ] E}

theorem lift_exists (hB : DenseRange B) (h : ∀ x,‖A x‖ ≤ ‖B x‖) :
    ∃ L : E →L[ℂ] E,(∀ x,L (B x) = A x) ∧ ∀ x,‖L x‖ ≤ ‖x‖ := by
  let S := Set.range B
  have hs : Dense S := hB
  choose u hu using fun x : S => x.property
  have he (x : S) : B (u x) = x.val := hu x
  let g := fun x : S => A (u x)
  have hg : LipschitzWith 1 g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (A (u x)) (A (u y)) ≤ ((1:NNReal):ℝ)*dist x.val y.val
    rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm,←map_sub]
    exact (h _).trans_eq (by rw [map_sub,he,he])
  let F := hs.extend g
  have hc : Continuous F := (hs.uniformContinuous_extend hg.uniformContinuous).continuous
  have hf (x) : F (B x) = A x := by
    let y : S := ⟨_,x,rfl⟩
    change F y.val = _
    rw [show F y.val = g y from hs.extend_eq hg.continuous y]
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    change ‖A (u y)-A x‖=0
    rw [←map_sub]
    refine le_antisymm ((h _).trans ?_) (norm_nonneg _)
    rw [map_sub,he,show y.val = B x from rfl,sub_self,norm_zero]
  let L : E →ₗ[ℂ] E := {
    toFun := F
    map_add' := by
      intro x y
      refine hB.induction_on₂ (p:=fun x y => F (x+y)=F x+F y)
        (isClosed_eq (by fun_prop) (by fun_prop)) ?_ x y
      intro a b
      rw [←map_add,hf,hf,hf,map_add]
    map_smul' := by
      intro a x
      change F (a • x) = a • F x
      refine hB.induction_on (p:=fun x => F (a • x)=a • F x) x
        (isClosed_eq (by fun_prop) (by fun_prop)) ?_
      intro b
      rw [←map_smul,hf,hf,map_smul] }
  refine ⟨⟨L,hc⟩,hf,fun x => ?_⟩
  refine hB.induction_on (p:=fun x => ‖F x‖ ≤ ‖x‖) x (isClosed_le hc.norm continuous_norm) ?_
  intro a
  rw [hf]
  exact h _

end UV.MassShell