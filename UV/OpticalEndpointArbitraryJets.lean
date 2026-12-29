import UV.OpticalEndpointArbitraryWords

/-! Successive source variations consist of finite sums of products of the reference determinant, dressed traces and open lines. No trace of an identity or smallness restriction on the reference operator occurs. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace AllStrength

open UV.ExpandedFredholm
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Terms
variable (A B:Terms H)

inductive Expr : (Terms H→ℂ) → Prop
| const (z:ℂ) : Expr (fun _=>z)
| det : Expr Terms.det
| read (L:(H→L[ℂ]H)→L[ℂ]ℂ) {f} : Word f → Expr (fun C=>L (f C))
| add {f g} : Expr f → Expr g → Expr (fun C=>f C+g C)
| mul {f g} : Expr f → Expr g → Expr (fun C=>f C*g C)

theorem Expr.zero_value {f:Terms H→ℂ} (hf:Expr f) : f (A.path B 0)=f A := by
  induction hf with
  | const => rfl
  | det => exact A.path_det B
  | read L h => exact congrArg L (h.zero_value A B)
  | add _ _ l r => exact congrArg₂ (·+·) l r
  | mul _ _ l r => exact congrArg₂ (·*·) l r

theorem Expr.mark {f:Terms H→ℂ} (hf:Expr f) :
    ∃ g,Expr g ∧ ∀ C:Terms H,C.live → HasDerivAt (fun z=>f (C.path B z)) (g C) 0 := by
  induction hf with
  | const D => exact ⟨_,.const 0,fun _ _=>hasDerivAt_const _ _⟩
  | det =>
    refine ⟨_,.mul .det (.mul (.const (-1)) (.read B.traceForm .res)),?_⟩
    intro C h
    have d:=C.response B C.res (C.right h)
    simpa only [path,trace_mark,neg_one_mul] using d
  | read L hf =>
    obtain ⟨_,u,k⟩:=hf.mark B
    exact ⟨_,.read L u,fun C h=>L.hasFDerivAt.comp_hasDerivAt 0 (k C h)⟩
  | add _ _ ih jh =>
    obtain ⟨_,u,k⟩:=ih
    obtain ⟨_,v,l⟩:=jh
    exact ⟨_,.add u v,fun C h=>(k C h).add (l C h)⟩
  | mul hf hg ih jh =>
    obtain ⟨_,u,k⟩:=ih
    obtain ⟨_,v,l⟩:=jh
    refine ⟨_,.add (.mul u hg) (.mul hf v),?_⟩
    intro C h
    have d:=(k C h).mul (l C h)
    rw [hf.zero_value C B,hg.zero_value C B] at d
    exact d

inductive Iterated : List (Terms H) → (Terms H→ℂ) → (Terms H→ℂ) → Prop
| nil {f} : Iterated [] f f
| cons {f g k B l} :
    (∀ C:Terms H,C.live → HasDerivAt (fun z=>f (C.path B z)) (g C) 0) →
    Iterated l g k → Iterated (B::l) f k

theorem Expr.iterate {f:Terms H→ℂ} (hf:Expr f) (marks:List (Terms H)) :
    ∃ k, Expr k ∧ Iterated marks f k := by
  induction marks generalizing f with
  | nil => exact ⟨f,hf,.nil⟩
  | cons B l ih =>
    obtain ⟨g,hg,d⟩:=hf.mark B
    obtain ⟨k,hk,s⟩:=ih hg
    exact ⟨k,hk,.cons d s⟩

end Terms

end AllStrength

end UV.OpticalMoment
