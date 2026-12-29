import UV.RelativisticFlightTowerClock
import UV.RelativisticFlightTowerRoof
import UV.RelativisticFlightTemporal

/-! The temporal potential uses one deterministic represented readout on each end. Its time indicator is inside the same occupation integral as the compensated jump process. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal RealInnerProductSpace Classical
open UV.Flight
open Product
namespace Model
variable (M:Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength SlabKernel
namespace Tower
namespace Visits
variable {n:ℕ}

def scalarSample (z:Photon) (t:ℝ):ℂ:=
  ((profile (M.momentum z.1)/‖M.momentum z.1‖:ℝ):ℂ)*UV.openingFourierWave z.2 t
def occupation (s u:ℝ) (z:Photon):ℝ→ℂ:=(Ioc s u).indicator (scalarSample M z)
def timeMark (s u:ℝ) (z:Photon):=Flight.temporal M.T (M.momentum z.1) (occupation M s u z)

theorem sample_m {Y:Type} [MeasurableSpace Y] {s u t:Y→ℝ} {z:Y→Photon}
    (r:Measurable z) (a:Measurable s) (b:Measurable u) (e:Measurable t):
    Measurable (fun y=>occupation M (s y) (u y) (z y) (t y)):=by
  refine Measurable.ite ((measurableSet_lt a e).inter (measurableSet_le e b)) ?_ measurable_const
  exact ((measurable_of_countable (fun k:Site=>((profile (M.momentum k)/‖M.momentum k‖:ℝ):ℂ))).comp
    r.fst).mul (wave_m r.snd e)

theorem sample_fixed (s u:ℝ) (z:Photon):Measurable (occupation M s u z):=
  sample_m M (z:=fun _=>z) (s:=fun _=>s) (u:=fun _=>u)
    measurable_const measurable_const measurable_const measurable_id

theorem sample_i (s u:ℝ) (z:Photon):Integrable (occupation M s u z) (Flight.slab M.T):=by
  have c:Continuous (scalarSample M z):=
    continuous_const.mul (UV.opening_fourier_wave_continuous _)
  exact (c.integrableOn_Icc.mono_set Ioc_subset_Icc_self).indicator measurableSet_Ioc

def clockBound (z:Photon):=profile (M.momentum z.1)*(M.T+2)*scalar M z
theorem clock_nn (z:Photon):0≤clockBound M z:=
  mul_nonneg (mul_nonneg (positive _) (add_nonneg M.ht.le (by norm_num))) (scalar_nn ..)

theorem primitive_price (s u:ℝ) (z:Photon) {t:ℝ} (h:t∈Icc 0 M.T):
    ‖Flight.primitive M.T (occupation M s u z) t‖≤clockBound M z:=by
  rw [Flight.primitive,occupation,setIntegral_indicator measurableSet_Ioc,Ioc_inter_Ioc]
  unfold scalarSample
  rw [integral_const_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg
    (div_nonneg (positive _) (norm_nonneg _))]
  refine (mul_le_mul_of_nonneg_left (span z.2 M.ht (le_max_of_le_left h.1)
    (min_le_left M.T u)) (div_nonneg (positive _) (norm_nonneg _))).trans_eq ?_
  unfold clockBound scalar
  ring

end Visits
end Tower
end Model
end UV.OpticalMoment
