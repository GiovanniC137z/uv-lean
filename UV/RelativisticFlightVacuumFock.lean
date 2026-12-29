import UV.RelativisticFlightVacuumFree

/-! Sum over every residual configuration exactly once per occupied orbital. Including the original mass and Maxwell terms gives the physical dispersion for an arbitrary finite configuration. -/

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

def residual (a:fibres n) (i:Signed n):Residual n:=(i.species,a.1.erase i)

theorem removed (a:fibres n) (i:Signed n) (p:i∈a.1):removal (residual a i) a i:=
  ⟨rfl,Finset.notMem_erase _ _,Finset.insert_erase p⟩

theorem no_slot (e r:ℝ) (a:fibres n) {s:Residual n} (k:s∉shadows a):
    slot M u s e all r (basisTest a) (basisTest a)=0:=by
  have z (d:Spatial):displacementOp M u s e r d (basisTest a)=0:=by
    rw [basisTest,displacementOp,LinearMap.sub_apply,gather_single,gather_single,
      no_component k,no_component k,sub_self]
  simp only [slot,element,overlap,z,inner_zero_left,mul_zero,integral_zero]

theorem dispersion (h:unitFrame u) (r:ℝ) (a:fibres n):
    free M.m (maxwell M) a+
      (∑' s:Residual n,(slot M u s 0 all r (basisTest a) (basisTest a)).re)=
      maxwell M a.2+∑ i∈a.1,Flight.energy M.m ‖M.momentum i.mode.2‖:=by
  have p:Set.InjOn (residual a) (a.1:Set (Signed n)):=by
    intro i hi j hj b
    have w:=removed a i hi
    rw [b] at w
    exact only_one w (removed a j hj)
  rw [tsum_eq_sum (s:=shadows a) (fun s hs=>by rw [no_slot M u 0 r a hs,Complex.zero_re])]
  change free M.m (maxwell M) a+
    ∑ s∈a.1.image (residual a),(slot M u s 0 all r (basisTest a) (basisTest a)).re=_
  rw [Finset.sum_image p]
  have t:∀ i∈a.1,(slot M u (residual a i) 0 all r (basisTest a) (basisTest a)).re=
      Flight.energy M.m ‖M.momentum i.mode.2‖-M.m:=fun i hi=>free_slot M u h r (removed a i hi)
  rw [Finset.sum_congr rfl t,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,free]
  ring

end UV.WilsonForm.FlightVacuum
