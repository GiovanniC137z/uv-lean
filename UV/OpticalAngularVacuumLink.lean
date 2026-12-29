import UV.OpticalAngularVacuumPrice

/-! The same physical heat kernel is used with either available absorption estimate. Only the proof of relative boundedness distinguishes the cases. -/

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

def link:Link Waves (Mode n) 8:=
  wilson M (price_lt M) e (connection_m M) (mode_on M u h) (opposite_on M u h)

def creator (r:ℝ):Occupied n→Occupied n→ℂ:=
  (link M e h).mean (Oscillator.basis MaxwellMode) (species false) (species true) r

def interaction:Form (Occupied n):=
  (link M e h).interaction (Oscillator.basis MaxwellMode) (species false) (species true)

theorem actual_columns (r:ℝ) (w:Waves) (i j:Mode n):
    (link M e h).val r w i j=
      ⟪modeVec M u i,SlabKernel.operator M.meshLaw (spatial M e r (connection M (r,w)))
        (modeVec M u (j.1,-j.2))⟫:=rfl

theorem subcritical (a:M.E.detPower<2):
    interaction M e h=offBlock M a e h:=rfl

theorem regular_hop:Fibre (interaction M e h):=
  (link M e h).interaction_fibre (Oscillator.basis MaxwellMode) (species_inj false) (species_inj true)

def price:=2*(1/M.m*(link M e h).C)

theorem nonneg_price:0≤price M e h:=by
  have a:=M.hm
  have b:=(link M e h).nn
  unfold price;positivity

theorem hop_price {r:ℝ} (a:r∈interval) (x:Occupied n):
    |(interaction M e h r x x).re|≤M.m*number x/2+price M e h*r^(-M.E.detPower)*‖embed _ x‖^2:=by
  have t:=(link M e h).interaction_bound (Oscillator.basis MaxwellMode)
    (species_inj false) (species_inj true) x x M.hm a
  rw [show (link M e h).s=M.E.detPower from rfl] at t
  refine (Complex.abs_re_le_norm _).trans (t.trans_eq ?_)
  unfold price
  ring

end UV.WilsonForm.AngularVacuum
