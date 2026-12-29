import UV.OpticalEndpointFormCharged

/-! The chord seen by the hopping term and the raised flight use the same Gaussian field. Its characteristic function identifies the law even when a particular chord has zero variance. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.FlightVacuum

set_option maxHeartbeats 1300000

open Band UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
variable {cal:Bool} (M:Model cal)
open ProbabilityTheory

def chord (r:ℝ) (a:Address) (x:Waves):=(connection M (r,x)).dose a 0

theorem chord_m (r:ℝ) (a:Address):Measurable (chord M r a):=
  (dose_m M 0).comp (f:=fun x=>((r,x),a)) (by fun_prop)

theorem chord_distribution (r:ℝ) (a:Address):
    (white MaxwellMode).map (chord M r a)=
      (gaussianReal 0 1).map (fun x=>‖lineVector M r a 0‖*x):=by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply_real,integral_map (chord_m M r a).aemeasurable (by fun_prop)]
  simp_rw [←Complex.ofReal_mul]
  change (∫ x,UV.SlabPhoton.Vacuum.character (t*(connection M (r,x)).dose a 0) ∂white MaxwellMode)=_
  rw [connection_law,gaussianReal_map_const_mul,charFun_gaussianReal]
  simp only [mul_zero,mul_one,NNReal.coe_mk,Complex.ofReal_zero,Complex.ofReal_div,
    Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat]
  congr 1
  ring

def normalFourth:ℝ:=∫ x:ℝ,x^4 ∂gaussianReal 0 1

theorem fourth_nn:0≤normalFourth:=integral_nonneg fun _=>by positivity

theorem chord_fourth (r:ℝ) (a:Address):
    (∫ x,chord M r a x^4 ∂white MaxwellMode)=‖lineVector M r a 0‖^4*normalFourth:=by
  rw [←integral_map (f:=fun x:ℝ=>x^4) (chord_m M r a).aemeasurable (by fun_prop),
    chord_distribution,integral_map (by fun_prop) (by fun_prop)]
  simp_rw [mul_pow]
  rw [integral_const_mul];rfl

theorem chord_mem (r:ℝ) (a:Address):MemLp (chord M r a) 4 (white MaxwellMode):=by
  have u:MemLp id 4 ((white MaxwellMode).map (chord M r a)):=by
    rw [chord_distribution,memLp_map_measure_iff (by fun_prop) (by fun_prop)]
    exact (memLp_id_gaussianReal' 4 (by norm_num)).const_mul _
  exact (memLp_map_measure_iff (by fun_prop) (chord_m M r a).aemeasurable).mp u

end UV.WilsonForm.FlightVacuum
