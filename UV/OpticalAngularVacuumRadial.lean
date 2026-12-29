import UV.RelativisticFlightVacuumEmpty
import UV.OpticalEndpointGapDirect
import UV.OpticalEndpointShiftStates

/-! The nonzero-mode and flat-bundle preparations already have angular components. Embed each radial component into the vacuum, preserving its exact mass. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.AngularVacuum

set_option maxHeartbeats 1300000

open Band UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
open Decay FlightVacuum
open UV.ContinueCollarHSIdentity
variable (v:RadialL2)

def radialEmpty (n:ℕ) (r:ℝ):Hilbert (fibres n):=v r • atom (Lowest.vac n)

theorem radial_norm (n:ℕ) (r:ℝ):‖radialEmpty v n r‖=‖v r‖:=by
  rw [radialEmpty,norm_smul,norm_atom,mul_one]

theorem radial_mem (n:ℕ):MemLp (radialEmpty v n) 2 dr:=by
  have a:MemLp (fun r=>v r) 2 dr:=by
    rw [show dr=radialMeasure from radial_measure_eq_open.symm]
    exact Lp.memLp v
  have g:AEStronglyMeasurable (radialEmpty v n) dr:=a.aestronglyMeasurable.smul_const _
  rw [memLp_two_iff_integrable_sq_norm g]
  simp only [radial_norm]
  exact (memLp_two_iff_integrable_sq_norm a.aestronglyMeasurable).mp a

def radialKet (n:ℕ):Block n:=(radial_mem v n).toLp _

theorem radial_mass (n:ℕ):‖radialKet v n‖^2=‖v‖^2:=by
  let x:=radialKet v n
  have a:=congrArg RCLike.re (L2.inner_def (𝕜:=ℂ) x x)
  rw [←integral_re (L2.integrable_inner (𝕜:=ℂ) x x)] at a
  simp only [←norm_sq_eq_re_inner] at a
  rw [radial_l2_norm_sq_integral v]
  refine a.trans ((integral_congr_ae ?_).trans
    (congrArg (fun μ:Measure ℝ=>∫ r,‖v r‖^2 ∂μ) radial_measure_eq_open.symm))
  filter_upwards [(radial_mem v n).coeFn_toLp] with r e
  unfold x radialKet
  rw [e,radial_norm]

end UV.WilsonForm.AngularVacuum
