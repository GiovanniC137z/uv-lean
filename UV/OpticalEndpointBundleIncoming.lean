import UV.OpticalEndpointBundleReadout

/-! A carrier-time boundary delta acts through the one-sided exponential on any square-integrable spatial test. The time can also be an endpoint of the slab. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable {cal : Bool} (M : Model cal)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary



open SlabKernel AllStrength Magnetic
variable {X:Type} [MeasurableSpace X] (K:Entry X) (μ:Measure X) [IsFiniteMeasure μ]

variable {I:Type} [DecidableEq I] (b:HilbertBasis I ℂ (Lp ℂ 2 (M.spaceTime μ)))
open UV.ExpandedFredholm

def rawStart (i:Bool) (s:ℝ) (v:Lp ℂ 2 μ) (p:ℝ × X) := M.directSlot i p.1 s*v p.2

omit [IsFiniteMeasure μ] in
theorem raw_norm (i:Bool) (s:ℝ) (v:Lp ℂ 2 μ) (p:ℝ × X) :
    ‖M.rawStart μ i s v p‖≤‖v p.2‖ := by
  rw [rawStart,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (M.slot_one ..)

theorem raw_mem (i:Bool) (s:ℝ) (v:Lp ℂ 2 μ) : MemLp (M.rawStart μ i s v) 2 (M.spaceTime μ) := by
  have a:Measurable (M.rawStart μ i s v):=(M.timeSlots.bareSlot_m i measurable_fst
    measurable_const).mul ((Lp.stronglyMeasurable v).measurable.comp measurable_snd)
  apply (memLp_two_iff_integrable_sq_norm a.aestronglyMeasurable).mpr
  refine (((Lp.memLp v).integrable_norm_pow (p:=2) (by norm_num)).comp_snd M.slab).mono'
    (a.norm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun p=>?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (M.raw_norm μ i s v p) _

def startSlot (i:Bool) (s:ℝ) (v:Lp ℂ 2 μ) := (M.raw_mem μ i s v).toLp _

theorem start_bound (i:Bool) (s:ℝ) (v:Lp ℂ 2 μ) :
    ‖M.startSlot μ i s v‖≤sqrt (M.slab.real univ)*‖v‖ := by
  have a:0≤M.slab.real univ:=measureReal_nonneg
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt a,Magnetic.norm_mass,Magnetic.norm_mass,
    ←smul_eq_mul,←integral_fun_snd (fun x=>‖v x‖^2)]
  apply integral_mono_of_nonneg (ae_of_all _ fun _=>sq_nonneg _)
    (((Lp.memLp v).integrable_norm_pow (p:=2) (by norm_num)).comp_snd M.slab)
  filter_upwards [(M.raw_mem μ i s v).coeFn_toLp] with p h
  rw [startSlot,h]
  exact pow_le_pow_left₀ (norm_nonneg _) (M.raw_norm μ i s v p) _

def incomingLine (i j:Bool) (s:ℝ) (v:Lp ℂ 2 μ) :=
  M.invBlock K μ b i j (M.startSlot μ j s v)

theorem incoming_bound (i j:Bool) (s:ℝ) (v:Lp ℂ 2 μ) :
    ‖M.incomingLine K μ b i j s v‖≤M.blockRate K μ*(sqrt (M.slab.real univ)*‖v‖) :=
  ((M.invBlock K μ b i j).le_opNorm _).trans (mul_le_mul (M.block_bound K μ b _ _)
    (M.start_bound μ _ _ _) (norm_nonneg _) (zero_le_one.trans (M.blockRate_one K μ)))

end Model

end UV.OpticalMoment
