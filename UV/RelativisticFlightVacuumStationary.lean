import UV.RelativisticFlightVacuumHamiltonian
import UV.OpticalEndpointCirclePreparation
import UV.OpticalEndpointCircleCoordinates

/-! Place arbitrary stationary normal data in the unweighted radial coordinate. The two factors are the square root of the quartic Jacobian and the neutral ground profile. -/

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

abbrev product:=dr.prod haar
def density (y:Polar):ℝ≥0∞:=ENNReal.ofReal (y.1^4)*squareProfile y

theorem density_m:Measurable density:=
  (measurable_fst.pow_const (4:ℕ)).ennreal_ofReal.mul profile_m

theorem density_finite (y:Polar):density y<⊤:=
  ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

theorem change_law:stationary=product.withDensity density:=by
  rw [volume_change,normalVolume,quarticBase,show radialMeasure=dr from
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
    prod_withDensity_left (f:=fun r:ℝ=>ENNReal.ofReal (r^4)) (by fun_prop)]
  rw [←withDensity_mul _ (measurable_fst.pow_const (4:ℕ)).ennreal_ofReal profile_m]
  rfl

def profileAmplitude (y:Polar):=(((y.1^2*neutralProfile y.1):ℝ):ℂ)*v y

theorem profileAmplitude_m:Measurable (profileAmplitude v):=
  ((measurable_fst.pow_const (2:ℕ)).mul (neutral_profile_normalized.1.comp measurable_fst)).complex_ofReal.mul
    (state_m v)

theorem density_sq (y:Polar):
    ‖profileAmplitude v y‖^2=(density y).toReal • ‖v y‖^2:=by
  rw [profileAmplitude,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,density,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),squareProfile,
    ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]
  ring

theorem profile_int :Integrable (fun y=>‖profileAmplitude v y‖^2) product:=by
  have i:Integrable (fun y=>‖v y‖^2) (product.withDensity density):=
    (congrArg (fun μ=>Integrable (fun y=>‖v y‖^2) μ) change_law).mp (state_int v)
  rw [integrable_withDensity_iff_integrable_smul' density_m (.of_forall density_finite)] at i
  simp only [density_sq]
  exact i

theorem profile_sq:(∫ y,‖profileAmplitude v y‖^2 ∂product)=‖v‖^2:=by
  rw [←state_sq,congrArg (fun μ=>∫ y,‖v y‖^2 ∂μ) change_law,integral_withDensity_eq_integral_toReal_smul density_m (.of_forall density_finite)]
  simp only [density_sq]

end UV.WilsonForm.FlightVacuum
