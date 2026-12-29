import UV.RelativisticFlightVacuumJoint
import UV.RelativisticFlightKinetic

/-! The density is the full massive jump law on the spatial cover. Truncations are used only to approximate the form from below. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.FlightVacuum

set_option maxHeartbeats 1300000

open Band UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
open UV.Flight

theorem square_int {m:ℝ} (hm:0<m):Integrable (fun z:Spatial=>‖z‖^2) (levy m):=by
  refine ⟨by fun_prop,(hasFiniteIntegral_iff_ofReal (.of_forall fun _=>sq_nonneg _)).mpr ?_⟩
  rw [jump_integral m (f:=fun a=>ENNReal.ofReal (‖a‖^2)) ((measurable_id.norm.pow_const (2:ℕ)).ennreal_ofReal)]
  exact (shift_int hm).lintegral_lt_top

structure Weight where
  val:Spatial→ℝ
  m:Measurable val
  nn:∀ z,0≤val z
  le:∀ z,val z≤1

def all:Weight:=⟨fun _=>1,measurable_const,fun _=>zero_le_one,fun _=>le_rfl⟩

def trim (N:ℕ):Weight where
  val z:=if 1≤(N:ℝ)*‖z‖^2 then 1 else 0
  m:=Measurable.ite (measurableSet_le measurable_const (by fun_prop))
    measurable_const measurable_const
  nn z:=by split <;> simp
  le z:=by split <;> simp

theorem trim_int {m:ℝ} (hm:0<m) (N:ℕ):Integrable (trim N).val (levy m):=by
  refine ((square_int hm).const_mul (N:ℝ)).mono' (trim N).m.aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg ((trim N).nn z)]
  simp only [trim]
  split
  · assumption
  positivity

theorem trim_limit {z:Spatial} (h:z≠0):∀ᶠ N in atTop,(trim N).val z=1:=by
  have a:0<‖z‖^2:=pow_pos (norm_pos_iff.mpr h) _
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/‖z‖^2))] with N u
  exact if_pos ((div_le_iff₀ a).mp u)

end UV.WilsonForm.FlightVacuum
