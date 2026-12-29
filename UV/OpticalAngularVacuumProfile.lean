import UV.OpticalAngularVacuumResults

/-! The change of measure is linear even on equivalence classes. At zeros of the density the profile amplitude itself vanishes, independently of the chosen representative. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.AngularVacuum

set_option maxHeartbeats 1300000

open Band UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
open Decay FlightVacuum
open CircleClock UV.OpticalCurrentCone

variable (v w:Model.State)

theorem vanishing {z:Polar} (a:FlightVacuum.density z=0):profileAmplitude v z=0:=by
  have t:=density_sq v z
  rw [a,ENNReal.toReal_zero,zero_smul] at t
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp t)

theorem lower_ae {p:Polar→Prop} (s:∀ᵐ y ∂stationary,p y):
    ∀ᵐ y ∂FlightVacuum.product,FlightVacuum.density y≠0→p y:=by
  rw [change_law,ae_withDensity_iff density_m] at s
  exact s

theorem profile_add:∀ᵐ z ∂FlightVacuum.product,
    profileAmplitude (v+w) z=profileAmplitude v z+profileAmplitude w z:=by
  filter_upwards [lower_ae (Lp.coeFn_add v w)] with z h
  by_cases k:FlightVacuum.density z=0
  · rw [vanishing _ k,vanishing _ k,vanishing _ k,zero_add]
  rw [profileAmplitude,h k,Pi.add_apply,mul_add]
  rfl

theorem profile_scale (t:ℂ):∀ᵐ z ∂FlightVacuum.product,
    profileAmplitude (t • v) z=t*profileAmplitude v z:=by
  filter_upwards [lower_ae (Lp.coeFn_smul t v)] with z h
  by_cases k:FlightVacuum.density z=0
  · rw [vanishing _ k,vanishing _ k,mul_zero]
  rw [profileAmplitude,h k,Pi.smul_apply,smul_eq_mul,mul_left_comm]
  rfl

def sliceFn (r:ℝ) (θ:CircleClock.Angle):=profileAmplitude v (r,θ)

theorem sections:∀ᵐ r ∂dr,MemLp (sliceFn v r) 2 haar:=by
  filter_upwards [(profile_int v).prod_right_ae] with r h
  exact (memLp_two_iff_integrable_sq_norm
    ((profileAmplitude_m v).comp measurable_prodMk_left).aestronglyMeasurable).mpr h

theorem slice_repr {r:ℝ} (a:MemLp (sliceFn v r) 2 haar) (j:ℤ):
    fourierBasis.repr (a.toLp _) j=angularValue v j r:=by
  rw [fourierBasis_repr]
  apply integral_congr_ae
  filter_upwards [a.coeFn_toLp] with θ e
  exact congrArg (fun y:ℂ=>fourier (-j) θ • y) e

theorem mode_add (j:ℤ):∀ᵐ r ∂dr,
    angularValue (v+w) j r=angularValue v j r+angularValue w j r:=by
  filter_upwards [Measure.ae_ae_of_ae_prod (profile_add v w),sections v,
    sections w,sections (v+w)] with r h a b c
  have g:c.toLp _=a.toLp _+b.toLp _:=by
    apply Lp.ext
    filter_upwards [c.coeFn_toLp,a.coeFn_toLp,b.coeFn_toLp,h,
      Lp.coeFn_add (a.toLp _) (b.toLp _)] with θ k l m q u
    rw [k,u,Pi.add_apply,l,m]
    exact q
  rw [←slice_repr _ c,←slice_repr _ a,←slice_repr _ b,g,map_add]
  rfl

theorem mode_scale (t:ℂ) (j:ℤ):∀ᵐ r ∂dr,
    angularValue (t • v) j r=t*angularValue v j r:=by
  filter_upwards [Measure.ae_ae_of_ae_prod (profile_scale v t)] with r h
  rw [angularValue,angularValue,←fourierCoeff.const_mul]
  apply integral_congr_ae
  filter_upwards [h] with θ e
  exact congrArg (fun y:ℂ=>fourier (-j) θ • y) e

end UV.WilsonForm.AngularVacuum
