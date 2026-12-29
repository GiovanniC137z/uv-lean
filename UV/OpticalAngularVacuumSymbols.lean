import UV.OpticalAngularVacuumRotation
import UV.OpticalAngularVacuumLink
import UV.RelativisticFlightVacuumColumn

/-! At zero charge the lifted Wilson matrix has the exact scalar multiplier of the graph expansion times a radius-independent involution on the active band. -/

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

variable {cal:Bool} (M:Model cal) {n:ℕ} {u:SpinFrame n} (h:unitFrame u)

theorem opposite_momentum (r:ℝ) (hr:r∈Ioc (0:ℝ) 1) (w:Waves)
    (k m:OpticalMoment.Site) (i j:Fin n):
    (link M 0 h).val r w (i,k) (j,m)=
      if k= -m then compress u (FlightVacuum.bare M r (M.momentum k)) i j else 0:=by
  refine (bare_column M u r w hr (j,-m) (i,k)).trans ?_
  dsimp only
  by_cases a:k= -m
  · rw [if_pos a,if_pos a,a]
  rw [if_neg a,if_neg a]

theorem scalar_bare (b:M.E.b=0) (r:ℝ) (x:Spatial) (i j:Fin 1):
    compress one (FlightVacuum.bare M r x) i j=(M.symbol r x:ℂ)*(1:Matrix (Fin 1) (Fin 1) ℂ) i j:=by
  fin_cases i
  fin_cases j
  simp [compress,FlightVacuum.bare,b,one,scalarBit]

theorem spin_bare (b:M.E.b=1) (r:ℝ) (hr:0<r) (x:Spatial) (i j:Fin 2):
    compress two (FlightVacuum.bare M r x) i j=(M.symbol r x:ℂ)*flipAt x i j:=by
  have a:FlightVacuum.bare M r x=(M.symbol r x:ℂ) • corner (bearing x).val:=by
    have t:corner (M.zoomSymbol M.spinSeed r x)=(M.symbol r x:ℂ) • corner (bearing x).val:=by
      rw [corner,optical_spin M b hr x,U,mul_smul_comm,smul_mul_assoc]
      rfl
    funext m l
    rw [FlightVacuum.bare,if_neg (by rw [b]; decide),t]
  rw [a,←rotate_entry,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_apply]
  rfl

def Channels (U:Spatial→Matrix (Fin n) (Fin n) ℂ):Prop:=
  (∀ x,(U x)ᴴ=U x ∧ U x*U x=1) ∧
  ∀ r∈Ioc (0:ℝ) 1,∀ w k m i j,(link M 0 h).val r w (i,k) (j,m)=
    if k= -m then (M.symbol r (M.momentum k):ℂ)*U (M.momentum k) i j else 0

theorem scalar_channels (b:M.E.b=0):Channels M one_unit (fun _=>1):=by
  refine ⟨fun _=>by simp,fun r a w k m i j=>?_⟩
  rw [opposite_momentum M one_unit r a,scalar_bare M b]

theorem spin_channels (b:M.E.b=1):Channels M two_unit flipAt:=by
  refine ⟨fun x=>⟨flip_adjoint x,flip_self x⟩,fun r a w k m i j=>?_⟩
  rw [opposite_momentum M two_unit r a,spin_bare M b r a.1]

end UV.WilsonForm.AngularVacuum
