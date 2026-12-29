import UV.RelativisticFlightVacuumBarrier

/-! Construct the dispersive Hamiltonian at real electric charge. The relative bound for the heat hop is used before adjoining the positive angular and covariant flight forms. The same shift works for every j and every ℓ. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.FlightVacuum

set_option maxHeartbeats 1300000

open Band UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
open Decay
variable (M:Model) (e:ℝ) {n:ℕ} {u:SpinFrame n} (h:unitFrame u)

abbrev basePart (n:ℕ):=diag M quartic 0 e n
abbrev hopping:=interaction M quartic e M.E.sub h

theorem room:∃ b:ℝ,Relative (entrance quartic n) (basePart M e n) (hopping M e h) b:=by
  obtain ⟨b,p,_⟩:=charged M M.E.sub e h quartic 0
  exact ⟨b,p⟩

def bound:ℝ:=(room M e h).choose
theorem common_shift:
    Relative (entrance quartic n) (basePart M e n) (hopping M e h) (bound M e h):=
  (room M e h).choose_spec

def totalForm (l j:ℤ) (x y:C (Occupied n)):ℂ:=
  shifted (entrance quartic n) (basePart M e n) (hopping M e h) (bound M e h) x y+
    quartic.potential (centrifugal quartic l j n) x y+jump M u e quartic x y

variable (l j:ℤ)

theorem flight_trial:Trial (entrance quartic n) (totalForm M e h l j):=by
  have a:=diag_reg M quartic 0 e n
  have f:=quartic.principal (faithful _) (total _) a.fibre a.2.2.1 a.2.2.2
  have t:=perturb f (common_shift M e h) (quartic.potential_pair (hop_reg M e M.E.sub h))
  exact (jump_admissible M u e quartic h).extend
    ((centrifugal_admissible quartic l j n).extend t)

def realization:Closed (entrance quartic n) (totalForm M e h l j):=
  (flight_trial M e h l j).close

theorem self_adjoint:
    (realization M e h l j).Hamiltonian (bound M e h):=
  Closed.hamiltonian _ _ (flight_trial M e h l j)

theorem physical_form (x:C (Occupied n)):
    ‖(realization M e h l j).z x‖^2-bound M e h*‖entrance quartic n x‖^2=
    (basePart M e n x x).re+(hopping M e h x x).re+
    (quartic.potential (centrifugal quartic l j n) x x).re+(jump M u e quartic x x).re:=by
  rw [Closed.square,totalForm,Complex.add_re,Complex.add_re,shifted_re]
  ring

end UV.WilsonForm.FlightVacuum
