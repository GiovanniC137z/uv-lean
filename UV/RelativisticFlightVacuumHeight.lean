import UV.ZeroKuboPhase
import UV.RelativisticFlightVacuumGaussian

/-! Read the horizontal chord at precisely the height a(r)+‖z‖ on the optical extension of the same Maxwell process. The auxiliary radial argument need not lie in the normal collar. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.FlightVacuum

set_option maxHeartbeats 1300000

open Band UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
variable {cal:Bool} (M:Model cal)

def liftRadius (r:ℝ) (z:Spatial):=((radius M r+‖z‖)/M.a)^M.E.γ⁻¹

theorem lift_m:Measurable (fun y:ℝ × Spatial=>liftRadius M y.1 y.2):=
  (((radius_m M).comp measurable_fst).add measurable_snd.norm |>.div_const M.a).pow_const _

theorem height (r:ℝ) (z:Spatial):
    radius M (liftRadius M r z)=radius M r+‖z‖:=by
  have a:=M.ha
  have w:=radius_pos M r
  have h:0<liftRadius M r z:=by unfold liftRadius;positivity
  rw [radius,if_pos h,Model.width,abs_of_pos h,liftRadius,←rpow_mul (by positivity),
    inv_mul_cancel₀ M.E.hg.ne',rpow_one,mul_div_cancel₀ _ a.ne']

def segment (x z:Spatial):Address:=(M.T,x,x+z)

theorem displacement (x z:Spatial):M.cord x (x+z) 0=z:=by
  have e:M.cover 0=0:=by
    ext i
    fin_cases i <;> simp [Model.cover,UV.repairTorusMomentum]
  rw [cord,e,add_zero,add_sub_cancel_left]

theorem raised_line (r:ℝ) (x z:Spatial) (j:MaxwellMode):
    line M (liftRadius M r z) (segment M x z) 0 j=
    √(exp (-(2*(radius M r+‖z‖)*‖M.momentum j.2.val‖))/‖M.momentum j.2.val‖/(2*M.cellSize))*
    (inner ℝ (polarization M j).val z*both (M.flatMean j.2.val x z)):=by
  simp only [line,segment,displacement,Band.amplitude,UV.NeutralTipMaxwell.weight,
    if_neg j.2.property,height,Model.momentum]

def phase (e r:ℝ) (z x:Spatial) (w:Waves):=
  Periodic.unit (e*chord M (liftRadius M r z) (segment M x z) w)

theorem phase_unit (e r:ℝ) (z x:Spatial) (w:Waves):‖phase M e r z x w‖=1:=Periodic.unit_size _

theorem phase_m (e:ℝ):Measurable (fun y:(ℝ × Spatial) × Mesh × Waves=>
    phase M e y.1.1 y.1.2 y.2.1.1 y.2.2):=by
  have m:Measurable (fun y:(ℝ × Spatial) × Mesh × Waves=>chord M (liftRadius M y.1.1 y.1.2)
      (segment M y.2.1.1 y.1.2) y.2.2):=(dose_m M 0).comp
    (((lift_m M).comp measurable_fst |>.prodMk measurable_snd.snd).prodMk
      (measurable_const (a:=M.T) |>.prodMk
        (measurable_snd.fst.fst.prodMk (measurable_snd.fst.fst.add measurable_fst.snd))))
  exact (measurable_const (a:=e) |>.mul m).complex_ofReal.mul_const Complex.I |>.cexp

end UV.WilsonForm.FlightVacuum
