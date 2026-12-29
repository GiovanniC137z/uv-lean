import UV.RelativisticFlightVacuumContraction
import UV.RelativisticFlightVacuumOrbitalLoss

/-! The displacement subtracts the covariantly translated removal amplitude. The sign of the electric charge is taken from the same species label used by the complete Gauss term. -/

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
variable (s:Residual n) (e:ℝ)

def charge (b:Bool) (e:ℝ):ℝ:=if b then -e else e
theorem sign_exact (i:Signed n):
    charge i.species e=signedUnit i*e:=by
  unfold charge signedUnit
  split <;> simp

def displacementOp (r:ℝ) (z:Spatial):Occupied n→ₗ[ℂ] Response M:=
  gather s (orbital M u)-gather s (carried M u (charge s.1 e) r z)

variable (r:ℝ) (z:Spatial)
theorem op_small (h:unitFrame u) (x:Occupied n):
    ‖displacementOp M u s e r z x‖≤2*‖embed _ x‖:=by
  rw [displacementOp,LinearMap.sub_apply,two_mul]
  exact (norm_sub_le ..).trans (add_le_add (contract s (orbital_on M u h) x)
    (contract s (carried_on M u _ _ _ h) x))

theorem op_one {a:fibres n} {i:Signed n} (w:removal s a i) (c:ℂ):
    displacementOp M u s e r z (Finsupp.single a c)=
      (c*Occupation.sign i s.2) • (orbital M u (i.mode,a.2)-
        carried M u (charge s.1 e) r z (i.mode,a.2)):=by
  rw [displacementOp,LinearMap.sub_apply,gather_single,gather_single,take_component w,
    take_component w,mul_smul,smul_sub,smul_sub]

theorem op_off {a:fibres n} (w:¬∃ i,removal s a i) (c:ℂ):
    displacementOp M u s e r z (Finsupp.single a c)=0:=by
  rw [displacementOp,LinearMap.sub_apply,gather_single,gather_single,
    component,component,dif_neg w,dif_neg w,sub_self]

theorem op_supported (x:Occupied n) (h:s∉x.support.biUnion shadows):
    displacementOp M u s e r z x=0:=by
  have t (v:Probe n→Response M):gather s v x=0:=by
    rw [gather,Finsupp.linearCombination_apply,Finsupp.sum]
    refine Finset.sum_eq_zero fun a ha=>?_
    rw [no_component (fun k=>h (Finset.mem_biUnion.mpr ⟨a,ha,k⟩)),smul_zero]
  rw [displacementOp,LinearMap.sub_apply,t,t,sub_self]

end UV.WilsonForm.FlightVacuum
