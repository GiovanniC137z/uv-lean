import UV.RelativisticFlightTowerInverse
import UV.OpticalEndpointBundleGlued

/-! Incoming columns with a variable channel energy. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal Classical
open Product
namespace Model
variable {M:Model}
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength SlabKernel
namespace Tower
namespace Rates
variable {X:Type} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
  (R:Rates M X) (K:Entry X) (μ:Measure X) [IsFiniteMeasure μ]

def rawStart (i:Bool) (s:ℝ) (v:Lp ℂ 2 μ) (p:ℝ × X) := (R.band p.2).directSlot i p.1 s*v p.2

omit [IsFiniteMeasure μ] [Countable X] [MeasurableSingletonClass X] in
theorem raw_norm (i:Bool) (s:ℝ) (v:Lp ℂ 2 μ) (p:ℝ × X) :
    ‖R.rawStart μ i s v p‖≤‖v p.2‖ := by
  rw [rawStart,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) ((R.band p.2).slot_one ..)

omit [IsFiniteMeasure μ] in
theorem raw_mem (i:Bool) (s:ℝ) (v:Lp ℂ 2 μ) : MemLp (R.rawStart μ i s v) 2 (M.spaceTime μ) := by
  have a:Measurable (R.rawStart μ i s v):=(measurable_from_prod_countable_left (f:=fun y:ℝ × X=>(R.band y.2).directSlot i y.1 s)
    fun x=>(R.band x).timeSlots.bareSlot_m i measurable_id measurable_const).mul ((Lp.stronglyMeasurable v).measurable.comp measurable_snd)
  apply (memLp_two_iff_integrable_sq_norm a.aestronglyMeasurable).mpr
  refine (((Lp.memLp v).integrable_norm_pow (p:=2) (by norm_num)).comp_snd M.slab).mono'
    (a.norm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun p=>?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (R.raw_norm μ i s v p) _

def startSlot (i:Bool) (s:ℝ) (v:Lp ℂ 2 μ) := (R.raw_mem μ i s v).toLp _

omit [IsFiniteMeasure μ] in
theorem start_bound (i:Bool) (s:ℝ) (v:Lp ℂ 2 μ) :
    ‖R.startSlot μ i s v‖≤sqrt (M.slab.real univ)*‖v‖ := by
  have a:0≤M.slab.real univ:=measureReal_nonneg
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt a,Magnetic.norm_mass,Magnetic.norm_mass,
    ←smul_eq_mul,←integral_fun_snd (fun x=>‖v x‖^2)]
  apply integral_mono_of_nonneg (ae_of_all _ fun _=>sq_nonneg _)
    (((Lp.memLp v).integrable_norm_pow (p:=2) (by norm_num)).comp_snd M.slab)
  filter_upwards [(R.raw_mem μ i s v).coeFn_toLp] with p h
  rw [startSlot,h]
  exact pow_le_pow_left₀ (norm_nonneg _) (R.raw_norm μ i s v p) _

end Rates
end Tower
end Model
end UV.OpticalMoment
