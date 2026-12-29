import UV.OpticalEndpointFormTurning

/-! The actual Gaussian law gives a strictly positive expectation for every lifted unit-amplitude scalar hop. Absolute summability justifies the full winding average. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

namespace Lowest
open Band
open UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder Decay
variable {cal:Bool} (M:Model cal) (d:Chart) (j:ℤ) (e:ℝ) {n:ℕ}
open UV.FixedShell UV.OpticalMoment.AllStrength SlabKernel
variable (b:M.E.b=0) (unit:M.g=1) (r:ℝ)

def wind (x y:Spatial) (k:LiftIndex) (w:Waves):=
  M.oneImage (fixed M r) (connection M (r,w)) e (M.T,x,y) k

theorem wind_m (x y:Spatial) (k:LiftIndex):Measurable (wind M e r x y k):=by
  have a:Measurable (fun w:Waves=>(connection M (r,w)).dose (M.T,x,y) k):=
    (connection_m M k).comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
  unfold wind Model.oneImage
  exact measurable_const.mul (Complex.continuous_exp.measurable.comp
    (measurable_const.mul ((measurable_const.mul a).complex_ofReal)))

theorem wind_int (x y:Spatial) (k:LiftIndex):
    Integrable (wind M e r x y k) (white MaxwellMode):=by
  refine (integrable_const (|M.g| *M.liftedDensity (M.lapseAt (fixed M r) M.T) x y k)).mono'
    (wind_m M e r x y k).aestronglyMeasurable ?_
  exact .of_forall fun _=>(M.oneImage_abs ..).le

include unit
theorem wind_strict (x y:Spatial) (k:LiftIndex):
    0<(∫ w,wind M e r x y k w ∂white MaxwellMode).re:=by
  have a:=M.lapseAt_pos (fixed M r) M.T
  have p:0<M.liftedDensity (M.lapseAt (fixed M r) M.T) x y k:=by
    unfold liftedDensity twoBandDisplacementDensity;positivity
  have m (w:Waves):wind M e r x y k w=
      (M.liftedDensity (M.lapseAt (fixed M r) M.T) x y k:ℂ)*
        Vacuum.character (e*(connection M (r,w)).dose (M.T,x,y) k):=by
    simp only [wind,Model.oneImage,unit,one_mul,Vacuum.character,mul_comm Complex.I]
  simp_rw [m]
  rw [integral_const_mul,connection_law,←Complex.ofReal_exp,←Complex.ofReal_mul,Complex.ofReal_re]
  exact mul_pos p (exp_pos _)

theorem winds_strict (x y:Spatial):
    0<(∫ w,∑' k,wind M e r x y k w ∂white MaxwellMode).re:=by
  have q:Summable (fun k=>∫ w,‖wind M e r x y k w‖ ∂white MaxwellMode):=by
    simp only [wind,oneImage_abs,integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
    exact (M.lifted_sum (M.lapseAt_pos (fixed M r) M.T) x y).mul_left _
  have h:=hasSum_integral_of_summable_integral_norm (wind_int M e r x y) q
  rw [←h.tsum_eq,Complex.re_tsum h.summable]
  exact (Complex.reCLM.hasSum h).summable.tsum_pos (fun k=>(wind_strict M e unit r x y k).le) 0
    (wind_strict M e unit r x y 0)

end Lowest

end UV.WilsonForm
