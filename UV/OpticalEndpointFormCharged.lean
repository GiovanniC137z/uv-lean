import UV.OpticalEndpointFormGauge
import UV.OpticalEndpointFormPhotons
import UV.OpticalEndpointFormLabels
import UV.OpticalEndpointFormRealize
import UV.OpticalEndpointFormSchur

/-! The same Coulomb-gauge Hamiltonian in all angular sectors. Its Wilson kernel is the periodized lifted heat hop with the actual oriented equal-time Maxwell field. All real charge and hopping parameters are allowed. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

open UV.ThermalPair UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
namespace Band
variable {cal:Bool} (M:Model cal)

abbrev Occupied (n:ℕ):=Test (Signed n) Counts
abbrev fibres (n:ℕ):=Label (Signed n) Counts
def diagonalBlock (d:Chart) (j:ℤ) (e:ℝ) (n:ℕ):Form (Occupied n):=
  base M d j e translateMode signedUnit (maxwell M)

variable (s:M.E.detPower<2) (e:ℝ) {n:ℕ} {u:SpinFrame n} (h:unitFrame u)
def physicalLink:Link Waves (Mode n):=
  wilson M s e (connection_m M) (mode_on M u h) (opposite_on M u h)
def offBlock:Form (Occupied n):=
  (physicalLink M s e h).interaction (Oscillator.basis MaxwellMode) (species false) (species true)

theorem charged (d:Chart) (j:ℤ):
    Realized d (diagonalBlock M d j e n) (offBlock M s e h):=by
  exact realize M (Oscillator.basis MaxwellMode) d j e _ _ _ _ _ _
    unit_le (maxwell_nn M) (species_inj false) (species_inj true)

theorem physical_columns (r:ℝ) (x:Waves) (i j:Mode n):
    (physicalLink M s e h).val r x i j=
    ⟪modeVec M u i,SlabKernel.operator M.meshLaw (spatial M e r (connection M (r,x)))
      (modeVec M u (j.1,-j.2))⟫:=rfl

end Band

end UV.WilsonForm
