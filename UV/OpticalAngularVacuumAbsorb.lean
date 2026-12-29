import UV.OpticalAngularVacuumLink
import UV.OpticalAngularVacuumFloor

/-! A single lower shift per action and angular gap. When the gap is positive, half its centrifugal potential absorbs the unscaled spinor price. At zero gap the actual subquadratic radial condition is used. -/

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

variable (δ:ℝ)

def allowed:Prop:=M.E.detPower<2 ∨ 0<δ

theorem two_prices (a:allowed M δ):
    ∃ s C:ℝ,0<s ∧ s<2 ∧ 0≤C ∧ ∀ r∈interval,
      price M e h*r^(-M.E.detPower)≤(δ^2/r^8)/2+C*r^(-s):=by
  rcases a with w|w
  · refine ⟨_,_,order_pos M,w,nonneg_price M e h,fun r _=>?_⟩
    exact le_add_of_nonneg_left (by positivity)
  obtain ⟨C,c,p⟩:=gap_absorb (order_pos M) (price_lt M) (nonneg_price M e h) w
  exact ⟨1,C,zero_lt_one,one_lt_two,c,p⟩

theorem local_control (a:allowed M δ):∃ s C:ℝ,
    Chart.LocalSmall (embed _) (floorBlock M e δ n) (interaction M e h) s C:=by
  obtain ⟨s,C,p,l,c,t⟩:=two_prices M e h δ a
  refine ⟨s,C,p,l,c,fun r hr x=>?_⟩
  have v:=mul_le_mul_of_nonneg_right (t r hr) (sq_nonneg ‖embed _ x‖)
  linarith only [v,hop_price M e h hr x,floor_price M e δ r hr x]

abbrev hop:=quartic.potential (interaction M e h)

theorem shift_exists (a:allowed M δ):
    ∃ B:ℝ,Relative (Decay.entrance quartic n) (floorPart M e δ n) (hop M e h) B:=by
  obtain ⟨s,C,k⟩:=local_control M e h δ a
  exact quartic.bound (floor_reg M e δ n).fibre (regular_hop M e h) k

variable (a:allowed M δ)

def shift:ℝ:=(shift_exists M e h δ a).choose
theorem relative:
    Relative (Decay.entrance quartic n) (floorPart M e δ n) (hop M e h) (shift M e h δ a):=
  (shift_exists M e h δ a).choose_spec

abbrev anchored:=shifted (Decay.entrance quartic n) (floorPart M e δ n) (hop M e h) (shift M e h δ a)

theorem anchored_trial:Trial (Decay.entrance quartic n) (anchored M e h δ a):=
  perturb (floor_principal M e δ n) (relative M e h δ a) (quartic.potential_pair (regular_hop M e h))

end UV.WilsonForm.AngularVacuum
