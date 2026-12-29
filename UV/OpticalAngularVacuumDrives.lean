import UV.OpticalAngularVacuumSymbols
import UV.OpticalAngularVacuumResults

/-! Choose the hole basis once at each momentum. Both the hop and its adjoint have the graph drive in that basis, with one scalar copy or two spin copies and the exact angular phase. -/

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
  (U:Spatial→Matrix (Fin n) (Fin n) ℂ)

def FourierBlock (p:M.Path) (φ:ℝ→ℂ) (w:Waves)
    (k m:OpticalMoment.Site) (t:ℝ):Matrix (Fin n) (Fin n) ℂ:=
  fun i j=>φ t*(link M 0 h).val (p.val t) w (i,k) (j,m)

def MatchesDrive:Prop:=
  ∀ p:M.Path,M.inside p→∀ φ w k m t,t∈Icc (0:ℝ) M.T→
    let X:=FourierBlock M h p φ w k m t
    let B:=U (M.momentum k)
    let V:=if k= -m then M.field p φ k t else 0
    X*B=V • (1:Matrix (Fin n) (Fin n) ℂ) ∧ Bᴴ*Xᴴ=conj V • (1:Matrix (Fin n) (Fin n) ℂ)

theorem drives (b:M.bias=0) (c:Channels M h U):MatchesDrive M h U:=by
  intro p hp φ w k m t ht X B V
  have d:X=V • B:=by
    ext i j
    dsimp only [X,FourierBlock,V,B]
    rw [c.2 _ (M.inside_point hp ht) w k m i j,Matrix.smul_apply,smul_eq_mul]
    by_cases a:k= -m
    · rw [if_pos a,if_pos a,Model.field,Model.drive,Model.charged,b,add_zero]
      ring
    rw [if_neg a,if_neg a,mul_zero,zero_mul]
  have a:X*B=V • (1:Matrix (Fin n) (Fin n) ℂ):=by
    rw [d,Matrix.smul_mul,show B*B=1 from (c.1 _).2]
  refine ⟨a,?_⟩
  rw [←Matrix.conjTranspose_mul,a,Matrix.conjTranspose_smul,Matrix.conjTranspose_one]
  rfl

def Active:Prop:=Channels M h U ∧ MatchesDrive M h U

theorem scalar_active (a:M.bias=0) (c:M.E.b=0):Active M one_unit (fun _=>1):=
  ⟨scalar_channels M c,drives M one_unit _ a (scalar_channels M c)⟩

theorem spin_active (a:M.bias=0) (c:M.E.b=1):Active M two_unit flipAt:=
  ⟨spin_channels M c,drives M two_unit _ a (spin_channels M c)⟩

end UV.WilsonForm.AngularVacuum
