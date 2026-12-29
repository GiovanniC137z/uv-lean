import UV.RelativisticFlightVacuumAngular

/-! A determinant price of order r⁻ˢ with s below eight is infinitesimal against the angular barrier. A positive common gap is needed only when radial Hardy control by itself does not suffice. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.AngularVacuum

set_option maxHeartbeats 1300000

open Band UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
open Decay FlightVacuum

theorem gap_absorb {s A δ:ℝ} (p:0<s) (h:s<8) (a:0≤A) (d:0<δ):
    ∃ C:ℝ,0≤C ∧ ∀ r∈interval,
      A*r^(-s)≤(δ^2/r^8)/2+C*r^(-(1:ℝ)):=by
  obtain ⟨C,c,w⟩:=OpticalPairVolume.hardy_volume_absorption
    (s:=s/4) (by positivity) (by linarith) (η:=δ^2/2) (by positivity) a
  refine ⟨C,c,fun r hr=>?_⟩
  have t:=w (r:=r^4) zero_lt_one (pow_pos hr.1 _)
  have v:(r^4)^(-(s/4))=r^(-s):=by
    rw [←Real.rpow_natCast_mul hr.1.le]
    congr 1
    push_cast
    ring
  rw [mul_one,one_rpow,mul_one,v,←pow_mul,show 4*2=8 by rfl,div_right_comm] at t
  refine t.trans (add_le_add le_rfl ?_)
  rw [Real.rpow_neg hr.1.le,Real.rpow_one]
  exact le_mul_of_one_le_right c (one_le_inv₀ hr.1 |>.mpr hr.2.le)

theorem price_lt {cal:Bool} (M:Model cal):M.E.detPower<8:=by
  cases cal
  · have a:M.E.α=1:=M.E.sub
    rcases M.E.slots with h|h <;> norm_num [Exponents.detPower,h,a]
  have a:M.E.detPower<2:=M.E.sub
  linarith

end UV.WilsonForm.AngularVacuum
