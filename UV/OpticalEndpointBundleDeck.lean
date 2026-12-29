import UV.OpticalEndpointBundleStatic
import UV.OpticalEndpointRotorDeck

/-! Quantized large-gauge changes of the holonomy on every winding of the actual magnetic kernel, before summing the lifts or inserting a bounded matrix multiplier. -/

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
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open AllStrength Magnetic UV.FixedShell Clifford
open scoped Matrix Matrix.Norms.L2Operator
open scoped Classical

open UV.SlabPhoton.Vacuum Rotor


def bundleWinding (k:LiftIndex) : Site := ![k.1,k.2.1,k.2.2]
variable {L:ℝ} (hL:0<L)
theorem box_cover (k:LiftIndex) :
    (M.box hL).cover k=L • omegaTorusInteger (bundleWinding k) := by
  have p (i:Fin 3) : (M.box hL).period i=L := by
    change 2*π/(2*π/L)=L
    field_simp
  unfold cover
  rw [p,p,p]
  ext i
  fin_cases i <;> simp [repairTorusMomentum,omegaTorusInteger,bundleWinding]

theorem bundle_box_twist (w:Cell) (x y:Spatial) (k:LiftIndex) :
    (M.box hL).bundleTwist (Rotor.bias L w) x y k=
      omegaWilsonTwist (angleAt w) (y-x+L • omegaTorusInteger (bundleWinding k)) L := by
  unfold bundleTwist Rotor.bias cord
  rw [M.box_cover hL,real_inner_smul_left,←div_eq_inv_mul]
  rfl

theorem magnetic_deck (p:(M.box hL).Path) (P:Parallel) (w:Cell) (n:Site)
    (t:ℝ) (x y:Mesh) (k:LiftIndex) :
    (M.box hL).magneticHop p P (Rotor.bias L (w+deck n)) t x y k*omegaGaugeEndpoint n x.1 L=
      (M.box hL).magneticHop p P (Rotor.bias L w) t x y k*omegaGaugeEndpoint n y.1 L := by
  simp only [magneticHop,M.bundle_box_twist hL,cell_shift]
  have e:=omega_wilson_large_gauge (angleAt w) x.1 y.1 (bundleWinding k) n hL
  dsimp only at e
  linear_combination (P.U x.1 y.1 k*(M.box hL).matrixLift p noField 0 t x y k)*e

end Model

end UV.OpticalMoment
