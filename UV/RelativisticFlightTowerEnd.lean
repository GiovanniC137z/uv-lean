import UV.RelativisticFlightTowerInverse
import UV.OpticalEndpointBundleGlued

/-! The outgoing boundary map and its pointwise formula. -/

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

def endRead (i:Bool) (t:ℝ) : Lp ℂ 2 (M.spaceTime μ)→L[ℂ]Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun:=fun f=>((R.timeRead K μ i f).atX t).vec μ
      map_add' := by
        intro f g
        apply Lp.ext
        let a:=fun v=>((R.timeRead K μ i v).atX t)
        filter_upwards [(a (f+g)).rep μ,(a f).rep μ,(a g).rep μ,
          Lp.coeFn_add ((a f).vec μ) ((a g).vec μ)] with x h k l r
        change (a (f+g)).vec μ x=(((a f).vec μ+(a g).vec μ):Lp ℂ 2 μ) x
        rw [h,r,Pi.add_apply,k,l]
        change (∫ z,(R.fullEdge K i).val (t,x) z*(f+g) z ∂M.spaceTime μ)=
          (∫ z,(R.fullEdge K i).val (t,x) z*f z ∂M.spaceTime μ)+
          ∫ z,(R.fullEdge K i).val (t,x) z*g z ∂M.spaceTime μ
        rw [←row_pair,←row_pair,←row_pair,inner_add_right]
      map_smul' := by
        intro c f
        apply Lp.ext
        let a:=fun v=>((R.timeRead K μ i v).atX t)
        filter_upwards [(a (c • f)).rep μ,(a f).rep μ,Lp.coeFn_smul c ((a f).vec μ)] with x h k r
        change (a (c • f)).vec μ x=(c • (a f).vec μ) x
        rw [h,r,Pi.smul_apply,k]
        change (∫ z,(R.fullEdge K i).val (t,x) z*(c • f) z ∂M.spaceTime μ)=
          c • ∫ z,(R.fullEdge K i).val (t,x) z*f z ∂M.spaceTime μ
        rw [←row_pair,←row_pair,inner_smul_right,smul_eq_mul] }
    (sqrt (M.chargeCost K μ)) (by
      intro f
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,sq_sqrt (M.chargeCost_nn K μ)]
      exact R.slice_control K μ i f t)

def depart := R.endRead K μ false M.T

theorem depart_rep (v:Lp ℂ 2 (M.spaceTime μ)) :
    ∀ᵐ x ∂μ,R.depart K μ v x=∫ y,(R.band x).directSlot false M.T y.1*K.hop y.1 x y.2*v y ∂M.spaceTime μ :=
  ((R.timeRead K μ false v).atX M.T).rep μ

end Rates
end Tower
end Model
end UV.OpticalMoment
