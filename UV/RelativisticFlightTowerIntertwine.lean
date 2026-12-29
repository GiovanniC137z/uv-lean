import UV.RelativisticFlightTowerChange
import UV.RelativisticFlightTowerCyclic

/-! Passing the cyclic projection through an inverse series and its adjoint. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.ThermalPair.Smeared ContinuousLinearMap
namespace Model.Tower.Sea
variable {J H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K:Type} [DecidableEq K] [DecidableEq J] {A:K × J→H→L[ℂ]H}
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {L:K→Type}
  (b:HilbertBasis J ℂ E) (c:∀ k,HilbertBasis (L k) ℂ E) (a:CAR A)

def inter (P B:H→L[ℂ]H):Prop:=∀ (d:Bool) v,P (swapOp d B v)=swapOp d B (P v)

theorem inter.recover {P B:H→L[ℂ]H} {d:Bool} (h:inter P (swapOp d B)):inter P B:=by
  intro f v
  cases d
  · exact h f v
  cases f
  · simpa [swapOp] using h true v
  exact h false v

omit [DecidableEq J] [CompleteSpace H] in
theorem commutant (P:H→L[ℂ]H) (A:J→H→L[ℂ]H) (f:∀ j v,P (A j v)=A j (P v))
    (c:J→ℂ) (B:H→L[ℂ]H) (h:HasSum (fun j=>c j • A j) B) (v:H):
    P (B v)=B (P v):=by
  have l:=((h.mapL (apply ℂ H v)).mapL P)
  have r:=h.mapL (apply ℂ H (P v))
  simp only [apply_apply,map_smul,f] at l r
  exact l.unique r

omit [DecidableEq J] in
theorem unwind (P:H→L[ℂ]H) (A:J→H→L[ℂ]H) (f:∀ j,inter P (A j))
    (c:J→ℂ) (B:H→L[ℂ]H) (h:HasSum (fun j=>c j • A j) B):inter P B:=by
  intro d v
  cases d
  · exact commutant P A (fun j=>f j false) c B h v
  have g:=h.star
  simp only [star_smul] at g
  exact commutant P (fun j=>star (A j)) (fun j=>f j true) (fun j=>star (c j)) _ g v

theorem revert_basis (P:H→L[ℂ]H) (h:∀ j,inter P (changed b c a j)):
    ∀ i,inter P (A i):=by
  rintro ⟨k,i⟩
  exact unwind P _ (fun j=>h ⟨k,j⟩) _ _ (reverse b c a k i)

end Model.Tower.Sea
end UV.OpticalMoment
