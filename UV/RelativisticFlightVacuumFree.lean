import UV.RelativisticFlightVacuumCAR

/-! With the electric charge set to zero the carried orbital is exactly a reciprocal plane wave times the original orbital. Evaluate the singular jump integral by the proved square-root symbol. -/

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

theorem carried_free (b:Bool) (r:ℝ) (z:Spatial) (i:Probe n):
    carried M u (charge b 0) r z i=M.placeWave i.1.2 z • orbital M u i:=by
  apply Lp.ext
  filter_upwards [carried_ae M u (charge b 0) r z i,orbital_ae M u i,
    Lp.coeFn_smul (M.placeWave i.1.2 z) (orbital M u i)] with y a f g
  rw [a,g,Pi.smul_apply,smul_eq_mul,f]
  have k:charge b 0=0:=by simp [charge]
  simp [shiftedRaw,phase,k,Periodic.unit]

def basisTest (a:fibres n):Occupied n:=Finsupp.single a 1

variable (h:unitFrame u) (r:ℝ) {a:fibres n} {s:Residual n} {i:Signed n}
include h
theorem free_increment (p:removal s a i) (z:Spatial):
    (element M u s 0 all r z (basisTest a) (basisTest a)).re=
    ‖(1:ℂ)-twoBandDisplacementWave (M.momentum i.mode.2) z‖^2/2:=by
  have v:M.placeWave i.mode.2 z=twoBandDisplacementWave (M.momentum i.mode.2) z:=by
    rw [Model.placeWave,real_inner_comm];rfl
  have y (a:ℂ) (x:Response M):x-a • x=(1-a) • x:=by rw [sub_smul,one_smul]
  rw [element_pos,basisTest,op_one M u s 0 r z p,carried_free,y]
  simp only [one_mul,norm_smul,norm_sign,(orbital_on M u h).norm_eq_one,
    mul_one,v,all]
  ring

theorem free_slot (p:removal s a i):
    (slot M u s 0 all r (basisTest a) (basisTest a)).re=
      Flight.psi M.m ‖M.momentum i.mode.2‖:=by
  have b:=element_int M u s 0 all h r (basisTest a) (basisTest a)
  let f:=fun z=>(element M u s 0 all r z (basisTest a) (basisTest a)).re
  have d (z):0≤f z:=by unfold f;rw [free_increment M u h r p];positivity
  have a₀:(slot M u s 0 all r (basisTest a) (basisTest a)).re=∫ z,f z ∂Flight.levy M.m:=
    (integral_re b).symm
  rw [a₀]
  apply (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg d) (Flight.psi_pos ..)).mp
  rw [ofReal_integral_eq_lintegral_ofReal (show Integrable f (Flight.levy M.m) from b.re)
    (.of_forall d)]
  simp only [f,free_increment M u h r p]
  exact Flight.kinetic_energy M.hm _

end UV.WilsonForm.FlightVacuum
