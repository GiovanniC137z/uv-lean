import UV.RelativisticFlightTowerSplit
import UV.RelativisticFlightTowerFeed

/-! The across-slab contribution factors through the boundary space without bounding the channel energies from above. -/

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
variable (L W:Entry X)

def segmentOp (r l i:Bool) (v:Lp ℂ 2 (M.half.spaceTime μ)) :=
  if r=l then
    (if r then -R.half.fullOp K μ (!i) v else R.half.fullOp K μ i v)
  else if i=l then
    (if i then -R.half.inlet μ (R.half.depart K μ v)
      else R.half.inlet μ (R.half.depart K μ v))
  else 0

theorem segment_rep (r l i:Bool) (v:Lp ℂ 2 (M.half.spaceTime μ)) :
    ∀ᵐ x ∂M.half.spaceTime μ,R.portion K μ r l i v x=R.segmentOp K μ r l i v x := by
  let F:=R.half.inlet μ (R.half.depart K μ v)
  filter_upwards [M.block_interior μ,operator_coe _ (R.half.fullEdge K i) v,
    operator_coe _ (R.half.fullEdge K (!i)) v,Lp.coeFn_neg (R.half.fullOp K μ (!i) v),
    R.half.inlet_rep μ (R.half.depart K μ v),Lp.coeFn_neg F,
    (Measure.quasiMeasurePreserving_snd (μ:=M.half.slab)).ae (R.half.depart_rep K μ v),
    Lp.coeFn_zero ℂ 2 (M.half.spaceTime μ)] with x hx a b c d e g z
  have h:R.portion K μ r l i v x=(∫ y,(R.band x.2).partSlot r l i x.1 y.1*K.hop y.1 x.2 y.2*v y
      ∂M.half.spaceTime μ):=by
    apply integral_congr_ae
    filter_upwards [M.block_interior μ] with y hy
    rw [←(R.band x.2).part_exact r l i (t:=x.1) (s:=y.1) hx hy]
    rfl
  change R.half.fullOp K μ i v x=_ at a
  change R.half.fullOp K μ (!i) v x=_ at b
  change (-F) x= -F x at e
  rw [h]
  have norm:(R.band x.2).half=R.half.band x.2:=rfl
  unfold segmentOp partSlot
  rw [norm,show (R.half.band x.2).T=M.half.T from rfl]
  by_cases q:r=l
  · simp only [if_pos q]
    by_cases t:r=true
    · simp only [if_pos t,neg_mul,integral_neg]
      rw [c,Pi.neg_apply,b]
      rfl
    simp only [if_neg t]
    exact a.symm
  simp only [if_neg q]
  by_cases p:i=l
  · simp only [if_pos p,mul_assoc,integral_const_mul]
    by_cases j:i=true
    · simp only [if_pos j]
      rw [e,show F x=_ from d,g,neg_mul]
      simp only [mul_assoc]
    simp only [if_neg j]
    rw [d,g]
    simp only [mul_assoc]
  simp only [if_neg p,zero_mul,integral_zero]
  exact z.symm

theorem both_segments (r i:Bool) (v:Lp ℂ 2 (M.spaceTime μ))
    (a:M.halved K false L) (d:M.halved K true W) :
    M.halfRead μ r (R.fullOp K μ i v)=R.segmentOp L μ r false i (M.halfRead μ false v)+
      R.segmentOp W μ r true i (M.halfRead μ true v) := by
  apply Lp.ext
  filter_upwards [R.separated K μ L W r i v a d,
    R.segment_rep L μ r false i (M.halfRead μ false v),
    R.segment_rep W μ r true i (M.halfRead μ true v),
    Lp.coeFn_add (R.segmentOp L μ r false i (M.halfRead μ false v))
      (R.segmentOp W μ r true i (M.halfRead μ true v))] with x e f g h
  rw [e,f,g,h,Pi.add_apply]

end Rates
end Tower
end Model
end UV.OpticalMoment
