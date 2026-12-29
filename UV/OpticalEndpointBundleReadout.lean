import UV.OpticalEndpointBundleMarks

/-! Evaluation at a fixed endpoint uses an integral row, never point evaluation of an arbitrary L² vector. -/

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

def endRead (i:Bool) (t:ℝ) : Lp ℂ 2 (M.spaceTime μ)→L[ℂ]Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun:=fun f=>((M.timeRead K μ i f).atX t).vec μ
      map_add' := by
        intro f g
        apply Lp.ext
        let a:=fun v=>((M.timeRead K μ i v).atX t)
        filter_upwards [(a (f+g)).rep μ,(a f).rep μ,(a g).rep μ,
          Lp.coeFn_add ((a f).vec μ) ((a g).vec μ)] with x h k l r
        change (a (f+g)).vec μ x=(((a f).vec μ+(a g).vec μ):Lp ℂ 2 μ) x
        rw [h,r,Pi.add_apply,k,l]
        change (∫ z,(M.fullEdge K i).val (t,x) z*(f+g) z ∂M.spaceTime μ)=
          (∫ z,(M.fullEdge K i).val (t,x) z*f z ∂M.spaceTime μ)+
          ∫ z,(M.fullEdge K i).val (t,x) z*g z ∂M.spaceTime μ
        rw [←row_pair,←row_pair,←row_pair,inner_add_right]
      map_smul' := by
        intro c f
        apply Lp.ext
        let a:=fun v=>((M.timeRead K μ i v).atX t)
        filter_upwards [(a (c • f)).rep μ,(a f).rep μ,Lp.coeFn_smul c ((a f).vec μ)] with x h k r
        change (a (c • f)).vec μ x=(c • (a f).vec μ) x
        rw [h,r,Pi.smul_apply,k]
        change (∫ z,(M.fullEdge K i).val (t,x) z*(c • f) z ∂M.spaceTime μ)=
          c • ∫ z,(M.fullEdge K i).val (t,x) z*f z ∂M.spaceTime μ
        rw [←row_pair,←row_pair,inner_smul_right,smul_eq_mul] }
    (sqrt (M.chargeCost K μ)) (by
      intro f
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,sq_sqrt (M.chargeCost_nn K μ)]
      exact M.slice_control K μ i f t)

theorem endRead_norm (i:Bool) (t:ℝ) :
    ‖M.endRead K μ i t‖≤sqrt (M.chargeCost K μ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (sqrt_nonneg _)
  intro f
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (M.chargeCost_nn K μ)]
  exact M.slice_control K μ i f t

end Model

end UV.OpticalMoment
