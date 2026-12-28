import UV.OpticalEndpointCircleSchedule
import UV.OmegaChiralAction
import UV.OmegaPolarizedTransfer

/-! Contraction on the physical Weyl space, including the contragredient hole and the actual two spin entries on each chiral summand. The geometry and electric variables need no change of coordinates. -/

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

abbrev WeylPair (L R : Type) := OmegaPair (OmegaWeyl L) (OmegaWeyl R)
def intertwiner (J : L ≃ₗᵢ[ℂ] R) : WeylPair L L ≃ₗᵢ[ℂ] WeylPair L R :=
  omegaPairedUnitary (omegaWeylPairing J)

structure Contraction (L : Type) [NormedAddCommGroup L] [InnerProductSpace ℂ L] (Ω : Type) where
  ports : Type
  edges : Ω→List (UV.FermionWick.Edge ports)
  scalar : Ω→ℂ
  ket : Ω→ports→Slots (WeylPair L L)
  row : Ω→ports→Module.Dual ℂ (Slots (WeylPair L L))

namespace Contraction
variable {Ω : Type} (D : Contraction L Ω) (J : L ≃ₗᵢ[ℂ] R)

def source (x : Ω) := graph (D.edges x) (D.scalar x) (D.ket x) (D.row x)
def chiral (x : Ω) := graph (D.edges x) (D.scalar x)
  (fun j=>polarized (intertwiner J).toLinearEquiv (D.ket x j))
  (fun j=>(polarized (intertwiner J).toLinearEquiv).symm.dualMap (D.row x j))

theorem signed : D.chiral J=D.source :=
  funext fun x=>graph_eq (intertwiner J).toLinearEquiv (D.edges x) (D.scalar x) (D.ket x) (D.row x)

end Contraction

theorem chiral_mark (J : L ≃ₗᵢ[ℂ] R) (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (s t : ℝ) (z : ℂ) (x : WeylPair L L) :
    let p := slotProject (omegaWeylPairing J) t (intertwiner J x)
    let q := slotProject (LinearIsometryEquiv.refl ℂ (OmegaWeyl L)) t x
    z • slotProject (omegaWeylPairing J) s
        (WithLp.toLp 2 (omegaWeylSymbol A p.fst,omegaWeylSymbol B p.snd)) =
      intertwiner J (z • slotProject (LinearIsometryEquiv.refl ℂ (OmegaWeyl L)) s
        (WithLp.toLp 2 (omegaWeylSymbol A q.fst,omegaWeylSymbol B q.snd))) := by
  refine angular_link (omegaWeylPairing J) _ _ _ ?_ s t z x
  intro u
  ext i
  change (∑ j,B i j • J (u j))=J (∑ j,B i j • u j)
  simp

end Model

end UV.OpticalMoment
