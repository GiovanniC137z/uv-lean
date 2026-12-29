import UV.PhotonLimitBohr

/-! The weak dual embeds injectively in the compact space of algebraic characters. Testing at all real multiples removes the angular ambiguity. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace Testing
variable {F:Type} [AddCommGroup F]
variable [Module ℝ F] [TopologicalSpace F]


def encode (z:WeakDual ℝ F):Space F:=
  ⟨fun f=>Circle.exp (z f),fun f g=>by dsimp only;rw [map_add z,Circle.exp_add]⟩
theorem encode_ct:Continuous (encode (F:=F)):=
  (continuous_pi fun f=>Circle.exp.continuous.comp (WeakDual.eval_continuous f)).subtype_mk _
theorem encode_inj:Function.Injective (encode (F:=F)):=by
  intro x y h
  apply ContinuousLinearMap.ext
  intro f
  by_contra b
  let r:=π/(x f-y f)
  have e:r*x f=π+r*y f:=by
    have d:x f-y f≠0:=sub_ne_zero.mpr b
    have t:r*(x f-y f)=π:=div_mul_cancel₀ _ d
    linarith
  have p:=congrArg (fun z:Space F=>z.val (r • f)) h
  change Circle.exp (x (r • f))=Circle.exp (y (r • f)) at p
  rw [map_smul x,map_smul y,smul_eq_mul,smul_eq_mul,e,Circle.exp_add] at p
  exact Circle.exp_pi_ne_one (mul_right_cancel (p.trans (one_mul _).symm))

theorem phase_at (z:WeakDual ℝ F) (f:F):
    coordinate f (encode z)=SlabPhoton.Vacuum.character (z f):=rfl

end Testing
end UV.PhotonLimit
