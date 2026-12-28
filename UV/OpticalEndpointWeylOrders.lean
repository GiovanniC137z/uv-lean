import UV.OpticalEndpointWeylEstimate

/-! Transport ordered contraction lists at the level of their integrands. Equality of the full terms includes the vacuum, auxiliary variables, angular sample, probe endpoints and every shared carrier measure. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable (M : Model)
open UV.OmegaPolarization UV.FermionWick
variable {L R : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
  [NormedAddCommGroup R] [InnerProductSpace ℂ R]

open CircleClock

structure WeylDiagram (L : Type) [NormedAddCommGroup L] [InnerProductSpace ℂ L] where
  ref : M.Sample
  w : Contraction L (M.Base ref.aux ref.n × ref.carrier)
  resolve : w.source=ref.F

structure WeylShifting (L : Type) [NormedAddCommGroup L] [InnerProductSpace ℂ L] where
  ref : M.Shifting
  w : Contraction L (M.Base (Aug ref.aux) ref.n × ref.carrier)
  resolve : w.source=ref.F

namespace WeylDiagram
variable {M} (J : L ≃ₗᵢ[ℂ] R) (q : M.WeylDiagram L)

def onPhysical : M.Sample :=
  {q.ref with
    F:=q.w.chiral J
    incidence:=by rw [q.w.signed J,q.resolve]; exact q.ref.incidence}

theorem identified : q.onPhysical J=q.ref := by
  unfold onPhysical
  simp only [q.w.signed J,q.resolve]

end WeylDiagram

namespace WeylShifting
variable {M} (J : L ≃ₗᵢ[ℂ] R) (q : M.WeylShifting L)

def onPhysical : M.Shifting :=
  {q.ref with
    F:=q.w.chiral J
    incidence:=by rw [q.w.signed J,q.resolve]; exact q.ref.incidence}

theorem identified : q.onPhysical J=q.ref := by
  unfold onPhysical
  simp only [q.w.signed J,q.resolve]

end WeylShifting

abbrev WeylOrders (L : Type) [NormedAddCommGroup L] [InnerProductSpace ℂ L] :=
  ℕ→List (M.WeylDiagram L)
abbrev ChangingOrders (L : Type) [NormedAddCommGroup L] [InnerProductSpace ℂ L] :=
  ℕ→List (M.WeylShifting L)

def carryOrders (J : L ≃ₗᵢ[ℂ] R) (A : M.WeylOrders L) : M.Orders :=
  fun n=>(A n).map (WeylDiagram.onPhysical J)
def carryShifts (J : L ≃ₗᵢ[ℂ] R) (A : M.ChangingOrders L) : M.GraphOrders :=
  fun n=>(A n).map (WeylShifting.onPhysical J)

theorem conserve_eq (J : L ≃ₗᵢ[ℂ] R) (A : M.WeylOrders L) :
    M.carryOrders J A=fun n=>(A n).map WeylDiagram.ref := by
  funext n
  exact List.map_congr_left fun q _=>q.identified J

theorem shifting_eq (J : L ≃ₗᵢ[ℂ] R) (A : M.ChangingOrders L) :
    M.carryShifts J A=fun n=>(A n).map WeylShifting.ref := by
  funext n
  exact List.map_congr_left fun q _=>q.identified J

end Model

end UV.OpticalMoment
