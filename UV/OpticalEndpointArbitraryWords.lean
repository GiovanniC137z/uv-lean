import UV.OpticalEndpointArbitraryResolvent

/-! An algebra of open operator words. Differentiating adds one insertion in each possible inverse position in its original noncommutative order. -/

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

inductive Word : (Terms H→(H→L[ℂ]H)) → Prop
| const (D:H→L[ℂ]H) : Word (fun _=>D)
| res : Word Terms.res
| add {f g} : Word f → Word g → Word (fun C=>f C+g C)
| mul {f g} : Word f → Word g → Word (fun C=>f C*g C)

theorem Word.zero_value {f:Terms H→H→L[ℂ]H} (hf:Word f) :
    f (A.path B 0)=f A := by
  induction hf with
  | const => rfl
  | res => rw [Terms.res,path_zero];rfl
  | add _ _ l r => exact congrArg₂ (·+·) l r
  | mul _ _ l r => exact congrArg₂ (·*·) l r

theorem Word.mark {f:Terms H→H→L[ℂ]H} (hf:Word f) :
    ∃ g,Word g ∧ ∀ C:Terms H,C.live → HasDerivAt (fun z=>f (C.path B z)) (g C) 0 := by
  induction hf with
  | const D => exact ⟨_,.const 0,fun _ _=>hasDerivAt_const _ _⟩
  | res => exact ⟨_,.mul (.mul .res (.const B.op)) .res,fun C h=>C.path_res B h⟩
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

end Terms

end AllStrength

end UV.OpticalMoment
