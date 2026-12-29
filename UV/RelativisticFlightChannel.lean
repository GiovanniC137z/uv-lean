import UV.RelativisticFlightLedger
import UV.OpticalEndpointWilson

/-! Helicity components can be taken after the derivative. The order-zero and order-one charged heat symbols have the calibrated lapse of the original model. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal RealInnerProductSpace Classical
open UV.Flight
open Product
namespace Model
variable (M:Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength
variable {n:ℕ}
open UV.FixedShell
variable {d:ℕ}

inductive HeatChannel where
  | scalar (b:M.E.b=0) (entry:ℝ→L[ℝ]ℂ)
  | spin (b:M.E.b=1) (entry:S→L[ℝ]ℂ)

namespace HeatChannel
variable {M} (A:M.HeatChannel)
def reduced (r:ℝ) (u:Directions d) (x:S):ℂ:=match A with
  | .scalar _ L=>M.residual M.scalarSeed L r u x
  | .spin _ L=>M.residual M.spinSeed L r u x

def derivative (r:ℝ) (u:Directions d) (x:S):ℂ:=match A with
  | .scalar _ L=>L (mark (M.zoomSymbol M.scalarSeed r) u x)
  | .spin _ L=>L (mark (M.zoomSymbol M.spinSeed r) u x)

theorem exact_factor (r:ℝ) (u:Directions d) (x:S):
    A.derivative r u x=(M.pulse r:ℂ)^d*A.reduced r u x:=by
  cases A with
  | scalar _ L=>exact M.residual_exact _ (twoBand_gaussian_hop_smooth ..) L r u x
  | spin _ L=>exact M.residual_exact _ (vhop_smooth ..) L r u x

theorem reduced_m {Y J:Type} [MeasurableSpace Y] [MeasurableSpace J]
    [Countable J] [MeasurableSingletonClass J] (g:J→Directions d)
    {r:Y→ℝ} {x:Y→S} {i:Y→J} (a:Measurable r) (b:Measurable x) (c:Measurable i):
    Measurable (fun y=>A.reduced (r y) (g (i y)) (x y)):=by
  cases A with
  | scalar _ L=>exact M.residual_m _ (twoBand_gaussian_hop_smooth ..) L g a b c
  | spin _ L=>exact M.residual_m _ (vhop_smooth ..) L g a b c

theorem reduced_pay (d:ℕ):∃ C:ℝ,0≤C ∧ ∀ r:ℝ,0<r→∀ u:Directions d,∀ x:S,
    ‖A.reduced r u x‖≤C*M.envelope r x:=by
  cases A with
  | scalar _ L=>
    obtain ⟨C,l,h⟩:=M.scalar_mark d
    exact ⟨‖L‖*C,by positivity,fun _ a u x=>
      M.residual_bound _ (twoBand_gaussian_hop_smooth ..) _ h a u x⟩
  | spin _ L=>
    obtain ⟨C,l,h⟩:=M.spin_mark d
    exact ⟨‖L‖*C,by positivity,fun _ a u x=>M.residual_bound _ (vhop_smooth ..) _ h a u x⟩

def jetCost (d:ℕ):=(A.reduced_pay d).choose
theorem jet_nn (d:ℕ):0≤A.jetCost d:=(A.reduced_pay d).choose_spec.1
theorem jet_bound {r:ℝ} (a:0<r) (u:Directions d) (x:S):
    ‖A.reduced r u x‖≤A.jetCost d*M.envelope r x:=(A.reduced_pay d).choose_spec.2 r a u x
end HeatChannel

end Model

end UV.OpticalMoment
