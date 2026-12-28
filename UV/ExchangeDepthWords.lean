import UV.ExchangeDepthCrossOccupy
import UV.ExchangeDepthTwinPhoton
import UV.ExchangeConnectedLog
import UV.SwitchedFinishJet

/-! Vacuum words, their two independent fermion signs and the labels of the remaining charged sites. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

attribute [local instance] Real.fact_zero_lt_one

def deltaN (b : Bool) : ℤ := if b then 1 else -1

def balanced (w : Fin 4→Bool) : Prop :=
  0≤deltaN (w 0) ∧ 0≤deltaN (w 0)+deltaN (w 1) ∧
  0≤deltaN (w 0)+deltaN (w 1)+deltaN (w 2) ∧
  deltaN (w 0)+deltaN (w 1)+deltaN (w 2)+deltaN (w 3)=0

theorem vacuum_words : ∀ w : Fin 4→Bool,balanced w ↔
    w=![true,false,true,false] ∨ w=![true,true,false,false] := by
  intro w
  have e : w=![w 0,w 1,w 2,w 3] := by funext i;fin_cases i <;> rfl
  rw [e]
  cases w 0 <;> cases w 1 <;> cases w 2 <;> cases w 3 <;> simp [balanced,deltaN]

def permutationWeight {K : Type*} [CommRing K] (P : Matrix (Fin 2) (Fin 2) K) (b : Bool) :=
  if b then P 0 1*P 1 0 else P 0 0*P 1 1

def sign {K : Type*} [CommRing K] (a b : Bool) : K := if a=b then 1 else -1

theorem signed_pairings {K : Type*} [CommRing K] (P H : Matrix (Fin 2) (Fin 2) K) :
    P.det*H.det = ∑ a : Bool,∑ b : Bool,
      sign a b * permutationWeight P a * permutationWeight H b := by
  rw [exchange_fermion_pairings]
  simp only [Fintype.sum_bool]
  simp [sign,permutationWeight]
  ring

def source (q : Cross T) (b : Bool) := if b then startPoint q 2 else startPoint q 0
def target (q : Cross T) (b : Bool) := if b then startPoint q 3 else startPoint q 1
def firstExit (flip : Bool) : Fin 4 := if flip then 3 else 1
def finalExit (flip : Bool) : Fin 4 := if flip then 1 else 3
def exitCarry (L : ℝ) (q : Cross T) (b : Bool) :=
  if b then orderedHopLattice L (wind q) else 0

theorem crossed_sites (L : ℝ) (q : Cross T) (f : Bool) :
    crossTime f q (firstExit f)=third q ∧ crossTime f q (finalExit f)=stopAt q ∧
    startPoint q (firstExit f)=target q f ∧
    startPoint q (firstExit f)+step L q (firstExit f)=source q (!f)+exitCarry L q f ∧
    residStart f q=source q f ∧ residStart f q+residStep f q=target q (!f) ∧
    startPoint q (finalExit f)=target q (!f) ∧
    startPoint q (finalExit f)+step L q (finalExit f)=source q f+exitCarry L q (!f) ∧
    (sign f (!f):ℤ) = -1 := by
  obtain ⟨_,u,_,v⟩ := join_edges L q
  have h : base q = startPoint q 0 := by simp [startPoint,exchangeStarts]
  rw [h] at v
  cases f <;> simp [crossTime,firstExit,finalExit,source,target,exitCarry,
    residStart,residStep,sign,u,v]

theorem circle_shifts (ℓ : ℤ) (θ : UnitAddCircle) :
    fourier ℓ θ * fourier 0 θ=fourier ℓ θ ∧
    fourier ℓ θ * fourier ℓ θ=fourier (ℓ+ℓ) θ ∧
    star (fourier ℓ θ) * fourier (ℓ+ℓ) θ=fourier ℓ θ ∧
    star (fourier ℓ θ) * fourier ℓ θ=fourier 0 θ := by
  refine ⟨(switched_character ℓ θ).1,fourier_add.symm,?_,(switched_character ℓ θ).2⟩
  rw [fourier_add,←mul_assoc,(switched_character ℓ θ).2,fourier_zero,one_mul]

end UV.BandExchange
