import UV.RelativisticFlightVacuumFreeDiagonal

/-! For an arbitrary finite superposition the diagonal mass plus the full jump integral at zero electric charge equals the free charged and photon energy. This verifies the reference kinetic sector used in the graph estimate. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.FlightVacuum

set_option maxHeartbeats 1300000

open Band UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
variable {cal:Bool} (M:Model cal)
variable {n:ℕ} (u:SpinFrame n)

theorem expand_right {D:Type} [AddCommGroup D] [Module ℂ D] {q:D→D→ℂ} (h:Pairing q)
    {I:Type} (v:I→D) (s:Finset I) (x:D):
    q x (∑ i∈s,v i)=∑ i∈s,q x (v i):=by
  rw [←h.swap,Lowest.finite_sum h,map_sum]
  exact Finset.sum_congr rfl fun _ _=>h.swap _ _

theorem resolve_slot (h:unitFrame u) (s:Residual n) (r:ℝ) (x:Occupied n):
    (slot M u s 0 all r x x).re=∑ a∈x.support,
      ‖x a‖^2*(slot M u s 0 all r (basisTest a) (basisTest a)).re:=by
  have b:=(slot_fibre M u s 0 all h).pair r
  have t:x=∑ a∈x.support,Finsupp.single a (x a):=x.sum_single.symm
  conv_lhs => rw [t,Lowest.finite_sum b,Complex.re_sum]
  refine Finset.sum_congr rfl fun a ha=>?_
  rw [expand_right b,Finset.sum_eq_single_of_mem a ha,unit_slot M u h]
  exact fun _ _ w=>off_diagonal M u h s r w.symm _ _

def freeValue (a:fibres n):=
  maxwell M a.2+∑ i∈a.1,Flight.energy M.m ‖M.momentum i.mode.2‖

theorem free_value (h:unitFrame u) (r:ℝ) (x:Occupied n):
    (level (free M.m (maxwell M)) x x).re+(∑' s:Residual n,(slot M u s 0 all r x x).re)=
      (level (freeValue M) x x).re:=by
  let v (a:fibres n) (s:Residual n):=‖x a‖^2*(slot M u s 0 all r (basisTest a) (basisTest a)).re
  have j (a:fibres n) (_:a∈x.support):Summable (v a):=by
    apply summable_of_ne_finset_zero (s:=shadows a)
    intro s hs
    unfold v
    rw [no_slot M u 0 r a hs,Complex.zero_re,mul_zero]
  rw [level_diag,level_diag,tsum_congr (fun s=>resolve_slot M u h s r x)]
  rw [Summable.tsum_finsetSum (f:=v) j,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _=>?_
  unfold v freeValue
  rw [tsum_mul_left,mul_comm (‖x a‖^2),←add_mul,dispersion M u h r a]

end UV.WilsonForm.FlightVacuum
