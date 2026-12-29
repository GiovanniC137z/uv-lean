import UV.RelativisticFlightVacuumColumn
import UV.RelativisticFlightVacuumEnergy

/-! Set the optical lapse to the square of the cube-root depth for both the scalar and first-derivative spinor hop. The electric charge and spatial hopping strength are unrestricted and the harmonic shift vanishes. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.FlightVacuum

set_option maxHeartbeats 1300000

open Band UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
open Decay
variable (M:Model) (e:ℝ) {n:ℕ} {u:SpinFrame n} (h:unitFrame u)

variable (g:ℝ) (b:ℕ) (hb:b=0 ∨ b=1)

def cubic:Exponents:=
  ⟨b,hb,2/3,1/3,by norm_num,by norm_num,by norm_num,by rcases hb with rfl|rfl <;> norm_num⟩

def calibrated:Model:=
  {M with E:=cubic b hb,g:=g,κ:=1,a:=1,hk:=zero_lt_one,ha:=zero_lt_one,bias:=0}

def depth (r:ℝ):=r^((1:ℝ)/3)

def Matches (K:Model):Prop:=
    K.m=M.m ∧ K.T=M.T ∧ K.δ=M.δ ∧ K.g=g ∧ K.E.b=b ∧ K.bias=0 ∧
    (∀ k,K.charged k=M.momentum k) ∧
    ∀ r∈interval, radius K r=depth r ∧ K.pulse r=depth r ∧ K.spread r=depth r ∧
      (∀ t,K.lapseAt (Band.fixed K r) t^2=depth r^2) ∧
      (∀ z,radius K (liftRadius K r z)=depth r+‖z‖) ∧
      ∀ k,(K.particle k).m=Flight.energy M.m ‖M.momentum k‖

theorem fit:Matches M g b (calibrated M g b hb):=by
  let K:=calibrated M g b hb
  have c (k:Site):K.charged k=M.momentum k:=add_zero _
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,c,fun r h=>?_⟩
  have w:radius K r=depth r:=by
    rw [radius,if_pos h.1,Model.width,abs_of_pos h.1,show K.a=1 from rfl,one_mul]
    rfl
  have p:K.pulse r=depth r:=by
    rw [Model.pulse,abs_of_pos h.1,show K.E.α/2=(1:ℝ)/3 by
      change 2/3/2=(1:ℝ)/3
      norm_num]
    rfl
  have s:K.spread r=depth r:=by rw [Model.spread,show K.κ=1 from rfl,sqrt_one,one_mul,p]
  refine ⟨w,p,s,fun t=>?_,fun z=>?_,fun k=>?_⟩
  · change K.spread (Band.clamp r)^2=depth r^2
    rw [Band.clamp,if_pos h,s]
  · exact (height K r z).trans (congrArg (·+‖z‖) w)
  change Flight.energy K.m ‖K.charged k‖=_
  rw [c]
  rfl

end UV.WilsonForm.FlightVacuum
