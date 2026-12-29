import UV.RelativisticFlightVacuumStationary

/-! All normal angular sectors are retained. Apply circle Parseval to almost every radial section before summing the radial norms. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.FlightVacuum

set_option maxHeartbeats 1300000

open Band UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
open CircleClock UV.OpticalCurrentCone UV.ContinueCollarHSIdentity
variable (v:Model.State)

def angularValue (j:ℤ) (r:ℝ):ℂ:=fourierCoeff (fun θ:CircleClock.Angle=>profileAmplitude v (r,θ)) j
def sectionMass (r:ℝ):=∫ θ,‖profileAmplitude v (r,θ)‖^2 ∂haar
theorem angular_m (j:ℤ):Measurable (angularValue v j):=by
  have m:Measurable (fun a:Polar=>fourier (-j) a.2 • profileAmplitude v a):=
    (((fourier (-j):ContinuousMap CircleClock.Angle ℂ).continuous.measurable).comp measurable_snd).smul (profileAmplitude_m v)
  exact (m.stronglyMeasurable.integral_prod_right' (ν:=haar)).measurable

theorem pointwise:
    ∀ᵐ r ∂dr,HasSum (fun j:ℤ=>‖angularValue v j r‖^2) (sectionMass v r):=by
  filter_upwards [(profile_int v).prod_right_ae] with r i
  let f:=fun θ:CircleClock.Angle=>profileAmplitude v (r,θ)
  have h:MemLp f 2 haar:=(memLp_two_iff_integrable_sq_norm
    ((profileAmplitude_m v).comp measurable_prodMk_left).aestronglyMeasurable).mpr i
  let F:=h.toLp f
  have a:∀ j:ℤ,angularValue v j r=fourierCoeff F j:=by
    intro j
    apply integral_congr_ae
    filter_upwards [h.coeFn_toLp] with w e
    exact congrArg (fun z:ℂ=>fourier (-j) w • z) e.symm
  have b:sectionMass v r=(∫ θ,‖F θ‖^2 ∂haar):=
    integral_congr_ae (h.coeFn_toLp.mono fun _ e=>congrArg (fun z:ℂ=>‖z‖^2) e.symm)
  have z:Summable (fun j:ℤ=>‖fourierCoeff F j‖^2):=by
    have k:=Memℓp.summable (by norm_num:0<(2:ℝ≥0∞).toReal) (fourierBasis.repr F).property
    simpa only [ENNReal.toReal_ofNat,rpow_two,fourierBasis_repr] using k
  simp only [a,b]
  exact (tsum_sq_fourierCoeff F) ▸ z.hasSum

theorem angular_sum:
    HasSum (fun j:ℤ=>∫ r,‖angularValue v j r‖^2 ∂dr) (‖v‖^2):=by
  rw [←profile_sq,integral_prod _ (profile_int v)]
  exact hasSum_integral_of_dominated_convergence (fun j r=>‖angularValue v j r‖^2)
    (fun j=>((angular_m v j).norm.pow_const _).aestronglyMeasurable)
    (fun _=>.of_forall fun _=>(Real.norm_of_nonneg (sq_nonneg _)).le)
    ((pointwise v).mono fun _ a=>a.summable)
    ((profile_int v).integral_prod_left.congr ((pointwise v).mono fun _ a=>a.tsum_eq.symm))
    (pointwise v)

end UV.WilsonForm.FlightVacuum
