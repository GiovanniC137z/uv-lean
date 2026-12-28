import UV.OpticalEndpointWilson
import UV.OpticalEndpointFrame

/-! Instantiation at both actual symbols, with a real-linear spin readout at each pair of Dirac indices. The residual is used as the single translated spatial trace hop or as an ordinary visit. -/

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
variable {cal : Bool} (M : Model cal)

open UV.FixedShell Clifford
variable {X : Type} [MeasurableSpace X] {n d : ℕ}
  {s : M.Base X n→Spatial} (hs : Measurable s)
  (D : FixedShell.Chord (M.Base X n) d) (A B : Bundle n) (eq : d=degree A+degree B)

include hs eq

theorem scalar_rule :
    ∃ H : M.Vertex X n,M.unsplit (some H) A B=
      M.wilsonValue M.scalarSeed Complex.ofRealCLM s D A B :=
  M.chord_rule hs D A B eq _ (twoBand_gaussian_hop_smooth _ _) _ (M.scalar_mark d)

theorem spin_rule (i j : Slot) :
    ∃ H : M.Vertex X n,M.unsplit (some H) A B=
      M.wilsonValue M.spinSeed (spinEntry i j) s D A B :=
  M.chord_rule hs D A B eq _ (vhop_smooth _ _) _ (M.spin_mark d)

end Model

end UV.OpticalMoment
