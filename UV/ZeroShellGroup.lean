import UV.ZeroShellAction

/-! Semidirect product, identity, and inverses of the induced operators. In particular the isometries are onto on the full complex Hilbert space. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology ComplexConjugate RealInnerProductSpace
namespace UV.MassShell

set_option maxHeartbeats 900000

theorem translated_form (a b : W) (A : Lorentz) (v : Vel) :
    form a v.val + form b (A.back.act v).val = form (a+A.L b) v.val := by
  have h := A.pair b (A.L.symm v.val)
  rw [A.L.apply_symm_apply] at h
  change form a v.val + form b (A.L.symm v.val) = _
  rw [←h]
  simp only [form,Prod.fst_add,Prod.snd_add,inner_add_left]
  ring

variable {gap : ℝ} (D : Massive Internal gap) (hD : D.scalarSpin)

include hD

theorem Massive.poincare (a b : W) (A B : Lorentz) (f : Packets) :
    D.act a A (D.act b B f)=D.act (a+A.L b) (A.after B) f := by
  apply Lp.ext
  filter_upwards [D.act_eval a A (D.act b B f),D.act_eval (a+A.L b) (A.after B) f,
    A.back.invariant.quasiMeasurePreserving.ae (D.act_eval b B f)] with v h k h'
  rw [h,k,h',D.exchangeRotation hD,D.translation,translated_form]
  exact congrArg (D.U (form (a+A.L b) v.val)) (pull_product (rotation A.back v)
    (rotation B.back (A.back.act v)) (rotation (A.after B).back v)
    (fun x => (roll_after B.back A.back v x).symm) (f (B.back.act (A.back.act v))))

omit hD in
theorem Lorentz.ext {A B : Lorentz} (h : ∀ w,A.L w=B.L w) : A=B := by
  cases A
  cases B
  congr
  exact ContinuousLinearEquiv.ext (funext h)

theorem Massive.backwards (a : W) (A : Lorentz) (f : Packets) :
    D.act (-(A.back.L a)) A.back (D.act a A f) = f := by
  rw [D.poincare hD,neg_add_cancel,
    show A.back.after A = standard from Lorentz.ext A.L.symm_apply_apply,D.identity]

theorem Massive.forwards (a : W) (A : Lorentz) (f : Packets) :
    D.act a A (D.act (-(A.back.L a)) A.back f) = f := by
  rw [D.poincare hD,map_neg,show A.L (A.back.L a) = a from A.L.apply_symm_apply a,
    add_neg_cancel,show A.after A.back = standard from Lorentz.ext A.L.apply_symm_apply,D.identity]

def Massive.unitary (hD : D.scalarSpin) (a : W) (A : Lorentz) : Packets ≃ₗᵢ[ℂ] Packets :=
  LinearIsometryEquiv.ofSurjective (D.act a A)
    (fun f => ⟨_,D.forwards hD a A f⟩)

end UV.MassShell