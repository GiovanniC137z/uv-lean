import UV.RelativisticFlightVacuumSymbol

/-! In the two-dimensional positive band the spin part of the derivative heat hop is a self-adjoint unitary. The bearing remains a unit vector also at zero momentum. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.AngularVacuum

set_option maxHeartbeats 1300000

open Band UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
open Decay FlightVacuum
open UV.FixedShell UV.FurtherOptical UV.OpticalMoment.AllStrength UV.OpticalMoment.Clifford
open UV.NeutralTipPair
open scoped Matrix Matrix.Norms.L2Operator

variable {n:ℕ} (u:SpinFrame n)

def E:Matrix Slot (Fin n) ℂ:=fun a i=>u i a

theorem isometric (h:unitFrame u):(E u)ᴴ*E u=1:=by
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply,←h i j]
  exact Finset.sum_congr rfl fun _ _=>mul_comm ..

theorem image:E two*(E two)ᴴ=FixedShell.particle:=by
  ext a b
  exact two_resolution a b

theorem rotate_entry (L:Spin) (i j:Fin n):
    ((E u)ᴴ*(L*E u)) i j=compress u L i j:=by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _=>?_
  rw [Matrix.mul_apply,mul_comm]
  rfl

def flipAt (x:Spatial):Matrix (Fin 2) (Fin 2) ℂ:=
  (E two)ᴴ*(corner (bearing x).val*E two)

theorem corner_involutive (x:Spatial):corner (bearing x).val*corner (bearing x).val=FixedShell.particle:=by
  have h:=(corner_projection (bearing x).val).2.1
  let z:=(bearing x).val
  have t:alpha z*alpha z=1:=U_sq x
  change corner z*(FixedShell.particle*alpha z*AllStrength.bridge)=_
  rw [←Matrix.mul_assoc,←Matrix.mul_assoc,h,corner,Matrix.mul_assoc FixedShell.particle,
    Matrix.mul_assoc FixedShell.particle,
    Matrix.mul_assoc (alpha z),bridge_alpha,←Matrix.mul_assoc (alpha z),t,one_mul,
    Matrix.mul_assoc,bridge_square,mul_one]

theorem flip_adjoint (x:Spatial):(flipAt x)ᴴ=flipAt x:=by
  rw [flipAt,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    corner_star,Matrix.mul_assoc]

theorem flip_self (x:Spatial):flipAt x*flipAt x=1:=by
  let K:=corner (bearing x).val
  let A:=E two
  have p:A*Aᴴ=FixedShell.particle:=image
  have d:K*FixedShell.particle=K:=(corner_projection _).2.1
  have r:K*K=FixedShell.particle:=corner_involutive x
  have i:Aᴴ*A=1:=isometric two two_unit
  change Aᴴ*(K*A)*(Aᴴ*(K*A))=1
  rw [Matrix.mul_assoc,←Matrix.mul_assoc (K*A),Matrix.mul_assoc K A,p,d,←Matrix.mul_assoc K,
    r,←p,Matrix.mul_assoc A,i,Matrix.mul_one,i]

end UV.WilsonForm.AngularVacuum
