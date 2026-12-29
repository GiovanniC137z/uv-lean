import UV.OpticalEndpointBundleUniform

/-! Every time-directed block has square-summable columns with a cost independent of the spatial basis, the magnetic sector and the harmonic connection. -/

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

theorem total_kernel (i:Bool) :
    squareCost (M.spaceTime μ) (M.fullEdge K i)≤M.slab.real univ*M.chargeCost K μ := by
  let F:=M.fullEdge K i
  let a:=fun x=>∫ z:ℝ × X,‖K.hop z.1 x z.2‖^2 ∂M.spaceTime μ
  have e:(∫ z:ℝ × X,a z.2 ∂M.spaceTime μ)=M.slab.real univ*M.chargeCost K μ:=by
    rw [integral_fun_snd a,smul_eq_mul,M.cost_swap]
  rw [squareCost,integral_prod _ (Magnetic.square_int _ _),←e]
  refine integral_mono_of_nonneg (ae_of_all _ fun _=>integral_nonneg fun _=>sq_nonneg _)
    ((M.row_integrable K μ).comp_snd M.slab) (ae_of_all _ fun x=>?_)
  apply integral_mono_of_nonneg (ae_of_all _ fun _=>sq_nonneg _) (M.integral_slice K μ x.2)
  refine ae_of_all _ fun z=>pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  change ‖M.directSlot i x.1 z.1*K.hop z.1 x.2 z.2‖≤_
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (M.slot_one ..)

theorem slot_op (i:Bool) :
    ‖M.fullOp K μ i‖≤Real.sqrt (M.slab.real univ*M.chargeCost K μ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (sqrt_nonneg _) ?_
  intro f
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (mul_nonneg measureReal_nonneg (M.chargeCost_nn _ _))]
  exact (Magnetic.square_op _ _ _).trans (mul_le_mul_of_nonneg_right (M.total_kernel K μ i)
    (sq_nonneg _))

end Model

end UV.OpticalMoment
