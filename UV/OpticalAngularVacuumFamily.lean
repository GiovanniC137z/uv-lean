import UV.OpticalAngularVacuumCharge
import UV.OpticalAngularVacuumDiagonal

/-! Uniformity in the angular block is crucial for trace-class preparations. There is one shift for the whole family and one common unnormalized vacuum. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.AngularVacuum

set_option maxHeartbeats 1300000

open Band UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
open Decay FlightVacuum
variable {cal:Bool} (M:Model cal) (e:ℝ) {n:ℕ} {u:SpinFrame n} (h:unitFrame u)

structure Family (I:Type) where
  gap:ℝ
  offset:ℝ
  jump:ℤ
  index:I→ℤ
  separates:∀ i,Separated gap offset jump (index i)

variable {I:Type} (F:Family I) (a:allowed M F.gap)

def formAt (i:I):=blockForm M e h F.gap F.offset F.jump (F.index i) a

def realizationAt (i:I):Closed (Decay.entrance quartic n) (formAt M e h F a i):=
  operatorBlock M e h F.gap F.offset F.jump (F.index i) a (F.separates i)

def OnBlocks:Prop:=
    ∀ i:I,let c:=realizationAt M e h F a i
          let B:=shift M e h F.gap a
          c.Hamiltonian B ∧
            (∀ x y:Block n,c.graph B x y ↔
              HasDerivWithinAt (fun t=>evolve c B t x) (-y) (Ici 0) 0) ∧
            ∀ v:Block n,Neutral v→∀ t:ℝ,Neutral (evolve c B t v)

theorem acts:OnBlocks M e h F a:=by
  intro i
  obtain ⟨t,b,_⟩:=physical_block M e h F.gap F.offset F.jump (F.index i) a (F.separates i)
  exact ⟨t,b,stable M e h F.gap F.offset F.jump (F.index i) a (F.separates i)⟩

variable (w:ℕ→I→Block n) (mass:ℕ→ℝ)

def matrix:=entry (formAt M e h F a) (realizationAt M e h F a) (shift M e h F.gap a) M.T w

def RealDiagonal:Prop:=
  OnBlocks M e h F a ∧
  (∀ k i,Neutral (w k i)) ∧
  (∀ k,HasSum (fun i=>‖w k i‖^2) (mass k)) ∧
  FinitePositive (matrix M e h F a w) (exp (M.T*shift M e h F.gap a)*∑' k,mass k)

theorem prepared (b:∀ k i,Neutral (w k i)) (f:∀ k,HasSum (fun i=>‖w k i‖^2) (mass k))
    (r:Summable mass) (p:∃ k,0<mass k):RealDiagonal M e h F a w mass:=
  ⟨acts M e h F a,b,f,
    bound_trace (formAt M e h F a) (realizationAt M e h F a) (shift M e h F.gap a) M.T w
      (fun i=>block_trial M e h F.gap F.offset F.jump (F.index i) a (F.separates i)) M.ht.le f r p⟩

end UV.WilsonForm.AngularVacuum
